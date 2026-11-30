(** Computed boundary cases for encoding acknowledged invocation as an
    Intersect reaction. Every path starts from the actual core initial state. *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus Services.Registry
  Ext.Intersect Ext.InvocationIntersect Ext.InvocationScheduler.
Import ListNotations.

Module InvocationExamples.

Definition R : Service := Registry nat nat Nat.eq_dec.
Definition vacant : St R := fun _ => None.
Definition key := 0.
Definition slot := 0.

Inductive Comp := Store | EventOwner | StaleOwner | Registrar | Caller | Work
                | NestedOwner | Outer | Inner.

Definition table (c : Comp) : @IComponent nat R Comp unit :=
  match c with
  | Store => mkI R [] [key] (PProvide (Σ := R) key vacant PDone) []
  | EventOwner => mkI R [] [] PDone [fun _ => Work]
  | NestedOwner => mkI R [key] [] PDone [fun _ => Outer]
  | Outer => mkI R [key] [] PDone [fun _ => Inner]
  | Inner => mkI R [key] [] PDone []
  | StaleOwner | Work =>
      mkI R [key] [] PDone (match c with StaleOwner => [fun _ => Work] | _ => [] end)
  | Registrar =>
      mkI R [key] [] (POp (Σ := R) key (Register nat nat slot 1) (fun _ => PDone))
        [fun _ => Work]
  | Caller =>
      mkI R [key] []
        (POp (Σ := R) key (Lookup nat nat slot)
           (fun v => match v with Some 1 => PDone | _ => PFail end))
        [fun _ => Work]
  end.

Definition stepI := istep Nat.eq_dec R table.
Definition run := irun Nat.eq_dec R table.
Definition core (l : @Label Comp) := @ICore Comp unit l.
Definition react (n : nat) := @IReact Comp unit n 0 tt.
Definition start := @init nat R Comp.
Definition append (before : option (@State nat R Comp)) (ls : list (@ILabel Comp unit)) :=
  match before with Some s => run s ls | None => None end.
Definition fiber_view (before : option (@State nat R Comp)) n :=
  match before with Some s => option_map (fun f => view_of R (life R f)) (fibers R s n)
                    | None => None end.
Definition live (before : option (@State nat R Comp)) n :=
  match before with
  | Some s => match fibers R s n with
              | Some f => match life R f with Active _ _ _ => true | _ => false end
              | None => false
              end
  | None => false
  end.
Definition registered (before : option (@State nat R Comp)) :=
  match before with
  | Some s => option_map (fun b => bst R b slot) (binds R s key)
  | None => None
  end.

Definition event_ready c :=
  run start (map core [OInsert Store; OInsert c; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1]).
Definition pending := append (event_ready EventOwner) [react 1].

(** The event has allocated fiber 3 but does not hold the visible Store. *)
Example react_allocates_without_capture : fiber_view pending 3 = Some [].
Proof. vm_compute. reflexivity. Qed.
Example immediate_begin_sees_original_generation :
  fiber_view (append pending [core (LBegin 3)]) 3 = Some [(key, 2)].
Proof. vm_compute. reflexivity. Qed.

(** The same reaction child can instead begin on the replacement pid. *)
Definition swap :=
  map core [ORestart 0; LUndo 0; LUnloaded 0; LBegin 0; LStep 0; LStep 0].
Example delayed_begin_sees_replacement_generation :
  fiber_view (append pending (swap ++ [core (LBegin 3)])) 3 = Some [(key, 4)].
Proof. vm_compute. reflexivity. Qed.

Definition stale := append (event_ready StaleOwner) [core (ORestart 0)].
Definition stale_pending := append stale [react 1].
Example accepted_reaction_from_stale_active_owner :
  live stale 1 = true /\ fiber_view stale 1 = Some [(key, 2)] /\
  fiber_view stale_pending 3 = Some [] /\
  append stale_pending [core (LBegin 3)] = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition directory_boot : list (@Label Comp) :=
  [OInsert Store; OInsert Registrar; OInsert Caller;
   LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1;
   LBegin 2; LStep 2; LStep 2].
Definition directory_ready := run start (map core directory_boot).
Definition hosted_child := append directory_ready [react 2; core (LBegin 6); core (LStep 6)].

(** The loaded dispatcher experimentally selected registration 1 by the
    actual Registry lookup in its program. The child pins the registry
    provider, while the separate, no-provision registrar owns the registration
    operation. It is the registrar's UOp that an actual [LUndo] removes. *)
Example dispatcher_and_registry_observe_the_registration :
  live hosted_child 2 = true /\ live hosted_child 6 = true /\
  registered hosted_child = Some (Some 1) /\ fiber_view hosted_child 6 = Some [(key, 3)].
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition withdrawn :=
  append hosted_child (map core [ODispose 1; LLeave 1; LUndo 1; LUnloaded 1; LRemove 1]).
Example separate_unprovided_registrar_undoes_while_call_still_active :
  registered withdrawn = Some None /\ live withdrawn 6 = true /\
  match withdrawn with Some s => fibers R s 1 = None | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Making the registrar the parent gives a narrower protection, through
    the head [USpawn]. That head can still force the admitted child into
    disposal without a separate host-completion condition. *)
Definition owner_leaving :=
  append directory_ready [react 1; core (LBegin 6); core (LStep 6);
                          core (ODispose 1); core (LLeave 1)].
Example owning_parent_preserves_earlier_effects_until_removal :
  registered owner_leaving = Some (Some 1) /\ live owner_leaving 6 = true /\
  append owner_leaving [core (LUndo 1)] = None.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example retiring_parent_can_request_disposal_of_active_work :
  match append owner_leaving [core (LRetireChild 1)] with
  | Some s => live (Some s) 6 = true /\ option_map (disposed R) (fibers R s 6) = Some true
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Definition invrun := invocation_run Nat.eq_dec R table.
Definition icore (label : @Label Comp) := @Core Comp unit label.
Definition invoke (owner : nat) := @Admit Comp unit owner 0 tt.
Definition confirm (scope : nat) := @Confirm Comp unit scope.
Definition expire (scope : nat) := @Expire Comp unit scope.
Definition invappend (before : option (@InvocationState nat R Comp)) ls :=
  match before with Some s => invrun s ls | None => None end.
Definition project (before : option (@InvocationState nat R Comp)) :=
  option_map (@underlying nat R Comp) before.
Definition directory_open := invrun (@initial nat R Comp) (map icore directory_boot).
Definition admitted_work := invappend directory_open [invoke 1].

Example atomic_admission_captures_now :
  option_map (@admitted nat R Comp) admitted_work = Some [(1, 6)] /\
  fiber_view (project admitted_work) 6 = Some [(key, 3)].
Proof. vm_compute. repeat split; reflexivity. Qed.

Example atomic_admission_rejects_closed_provider :
  invappend directory_open [icore (ORestart 0); invoke 1] = None.
Proof. vm_compute. reflexivity. Qed.

Definition provider_disposing_before_admission :=
  invappend directory_open [icore (ODispose 0)].

(** Native visibility is still open until the provider leaves Active. Checking
    the actual captured provision closes the intervening admission window. *)
Example pending_provider_disposal_closes_admission_before_native_leave :
  live (project provider_disposing_before_admission) 0 = true /\
  match provider_disposing_before_admission with
  | Some before =>
      option_map (disposed R) (fibers R (underlying R before) 0) = Some true /\
      atomic_react_begin Nat.eq_dec R table (underlying R before) 1 0 tt <> None /\
      invappend provider_disposing_before_admission [invoke 1] = None
  | None => False
  end.
Proof. vm_compute. repeat split; discriminate || reflexivity. Qed.

Example atomic_admission_rejects_uncaptured_dependency :
  invrun (@initial nat R Comp)
    (map icore [OInsert Store; OInsert EventOwner;
                LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1] ++ [invoke 1]) = None.
Proof. vm_compute. reflexivity. Qed.

Definition closing_during_work :=
  invappend admitted_work [icore (LStep 6); icore (ORestart 0); icore (ODispose 1); icore (LLeave 1)].

(** The provider is hidden and the owner's core view is stale. The scope
    can retain its captured binding while its target is absent, rather
    than having the scheduler force it to drop all authority. *)
Example guarded_work_retains_its_view_before_settlement :
  live (project closing_during_work) 6 = true /\
  fiber_view (project closing_during_work) 6 = Some [(key, 3)] /\
  invappend closing_during_work [icore (LLeave 6)] = None /\
  invappend closing_during_work [icore (ODispose 6)] = None /\
  invappend closing_during_work [icore (LRetireChild 1)] = None /\
  append (project closing_during_work) [core (LLeave 6)] <> None.
Proof. vm_compute. repeat split; discriminate || reflexivity. Qed.

Definition acknowledged := invappend closing_during_work [confirm 6].
Example confirmation_closes_admission_and_owner_still_holds :
  match acknowledged with
  | Some s =>
      pending_scope R s 6 = false /\ live_scope R s 1 = true /\
      invappend acknowledged [confirm 6] = None /\
      invappend acknowledged [icore (LUndo 1)] = None
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition drained := invappend acknowledged
  (map icore [LLeave 6; LUnloaded 6; LRemove 6;
              LUndo 1; LUndo 1; LUnloaded 1; LRemove 1]).
Example child_removal_releases_owner_and_undoes_registration :
  match drained with
  | Some s => fibers R (underlying R s) 6 = None /\ fibers R (underlying R s) 1 = None /\
      live_scope R s 1 = false /\ registered (project drained) = Some None
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example healthy_pending_work_cannot_expire :
  invappend admitted_work [expire 6] = None /\
  invappend admitted_work [confirm 6] <> None.
Proof. vm_compute. split; discriminate || reflexivity. Qed.

Definition provider_restarting :=
  invappend admitted_work [icore (LStep 6); icore (ORestart 0)].
Definition owner_disposing :=
  invappend admitted_work [icore (LStep 6); icore (ODispose 1)].

(** Closing either half of the lifetime intersection enables expiry.
    The provider restart needs no disposal bit, and in the second path
    only the owner is disposed. *)
Example either_retiring_endpoint_allows_expiry :
  live (project provider_restarting) 1 = true /\
  match provider_restarting, owner_disposing with
  | Some pr, Some od =>
      option_map (disposed R) (fibers R (underlying R pr) 0) = Some false /\
      live (project owner_disposing) 0 = true /\
      option_map (disposed R) (fibers R (underlying R od) 1) = Some true /\
      invappend provider_restarting [expire 6] <> None /\
      invappend owner_disposing [expire 6] <> None
  | _, _ => False
  end.
Proof. vm_compute. repeat split; discriminate || reflexivity. Qed.

Definition expired_work := invappend closing_during_work [expire 6].

Example terminal_causes_share_physical_disposal_and_are_exclusive :
  project expired_work = project acknowledged /\
  match expired_work, acknowledged with
  | Some ex, Some ok =>
      confirmed R ex = [] /\ expired R ex = [6] /\
      confirmed R ok = [6] /\ expired R ok = [] /\
      invappend expired_work [confirm 6] = None /\
      invappend expired_work [expire 6] = None /\
      invappend acknowledged [expire 6] = None
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition expired_drained := invappend expired_work
  (map icore [LLeave 6; LUnloaded 6; LRemove 6;
              LUndo 1; LUndo 1; LUnloaded 1; LRemove 1]).

Example expiry_still_waits_for_physical_child_removal :
  invappend expired_work [icore (LUndo 1)] = None /\
  match expired_drained with
  | Some s =>
      fibers R (underlying R s) 6 = None /\ fibers R (underlying R s) 1 = None /\
      expired R s = [6] /\ registered (project expired_drained) = Some None
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition nested_ready :=
  invrun (@initial nat R Comp)
    (map icore [OInsert Store; OInsert NestedOwner;
                LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1] ++
     [invoke 1; icore (LStep 3)]).

Example nested_admission_inherits_the_active_outer_view :
  option_map (@admitted nat R Comp) (invappend nested_ready [invoke 3]) =
    Some [(3, 4); (1, 3)] /\
  fiber_view (project nested_ready) 3 = Some [(key, 2)] /\
  fiber_view (project (invappend nested_ready [invoke 3])) 4 = Some [(key, 2)].
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition stale_outer := invappend nested_ready [icore (ORestart 0)].

Example nested_admission_refuses_the_stale_outer_view :
  live (project stale_outer) 3 = true /\
  fiber_view (project stale_outer) 3 = Some [(key, 2)] /\
  invappend stale_outer [invoke 3] = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

Print Assumptions nested_admission_inherits_the_active_outer_view.
Print Assumptions nested_admission_refuses_the_stale_outer_view.
Print Assumptions delayed_begin_sees_replacement_generation.
Print Assumptions accepted_reaction_from_stale_active_owner.
Print Assumptions separate_unprovided_registrar_undoes_while_call_still_active.
Print Assumptions owning_parent_preserves_earlier_effects_until_removal.
Print Assumptions retiring_parent_can_request_disposal_of_active_work.
Print Assumptions atomic_admission_captures_now.
Print Assumptions atomic_admission_rejects_closed_provider.
Print Assumptions pending_provider_disposal_closes_admission_before_native_leave.
Print Assumptions atomic_admission_rejects_uncaptured_dependency.
Print Assumptions guarded_work_retains_its_view_before_settlement.
Print Assumptions confirmation_closes_admission_and_owner_still_holds.
Print Assumptions child_removal_releases_owner_and_undoes_registration.

Print Assumptions healthy_pending_work_cannot_expire.
Print Assumptions either_retiring_endpoint_allows_expiry.
Print Assumptions terminal_causes_share_physical_disposal_and_are_exclusive.
Print Assumptions expiry_still_waits_for_physical_child_removal.

End InvocationExamples.

(** Failed work itself can start guarded expiry while its owner is open. *)
Module InvocationQuietExamples.

Inductive ComponentId := Owner | Scope.
Definition Sigma := Registry nat nat Nat.eq_dec.
Definition component (id : ComponentId) : @IComponent nat Sigma ComponentId unit :=
  match id with
  | Owner => mkI Sigma [] [] PDone [fun _ => Scope]
  | Scope => mkI Sigma [] [] PFail []
  end.

Definition apply_suffix (before : option (@InvocationState nat Sigma ComponentId))
    (labels : list (@InvocationLabel ComponentId unit)) :=
  match before with
  | Some state => invocation_run Nat.eq_dec Sigma component state labels
  | None => None
  end.

Definition accepted_prefix : option (@InvocationState nat Sigma ComponentId) :=
  invocation_run Nat.eq_dec Sigma component (initial Sigma)
    [@Core ComponentId unit (OInsert Owner);
     @Core ComponentId unit (LBegin 0); @Core ComponentId unit (LStep 0);
     @Admit ComponentId unit 0 0 tt; @Core ComponentId unit (LStep 1)].

Definition expired_failure := apply_suffix accepted_prefix [@Expire ComponentId unit 1].

Example failed_scope_can_expire_with_open_endpoints :
  match accepted_prefix, expired_failure with
  | Some before, Some after =>
      pending_scope Sigma before 1 = true /\
      captured_endpoint_closing Sigma (underlying Sigma before) 1 = false /\
      blocks_retirement Sigma before 1 = true /\
      invocation_step Nat.eq_dec Sigma component before
        (@Core ComponentId unit (LUnloaded 1)) = None /\
      pending_scope Sigma after 1 = false /\
      confirmed Sigma after = [] /\ expired Sigma after = [1] /\
      apply_suffix expired_failure [@Confirm ComponentId unit 1] = None
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Print Assumptions failed_scope_can_expire_with_open_endpoints.

Definition removed_failure :=
  apply_suffix expired_failure
    [@Core ComponentId unit (LUnloaded 1); @Core ComponentId unit (LRemove 1)].

Example failed_scope_drains_without_host_confirmation :
  match removed_failure with
  | Some state =>
      fibers Sigma (underlying Sigma state) 1 = None /\
      closing Sigma (underlying Sigma state) 0 = false /\
      live_scope Sigma state 0 = false /\
      confirmed Sigma state = [] /\ expired Sigma state = [1]
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Print Assumptions failed_scope_drains_without_host_confirmation.

End InvocationQuietExamples.
