(** * A startup read of live contributions can distinguish quiet schedules

    Both schedules install the same provider and begin the contributor and
    reader against its provision. Only the order of the contribution and
    read changes. The reader stores the returned number in its own
    provision, which is still different after both schedules end quiet. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Service Calculus Preservation Progress Recovery Confluence Summary
  Services.Contrib Services.ContribConf Services.FrozenContrib.
Import ListNotations.

Definition public_name (_ : nat) := true.
Definition live_service : Service :=
  Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec public_name (fun v => v).

Definition source_key := 0.
Definition result_key := 1.
Definition contribution : Entry nat nat nat := (4, 0, 7).
Definition stored (value : nat) : St live_service := [(0, 0, value)].

Definition observed_number (answer : option (Res nat nat)) :=
  match answer with Some (ROne _ value) => value | _ => 0 end.

Definition components (id : nat) : @Component nat live_service nat :=
  match id with
  | 0 => mkComponent [] [source_key] (PProvide (Σ:=live_service) source_key [] PDone) []
  | 1 => mkComponent [source_key] []
      (POp (Σ:=live_service) source_key (Contribute contribution) (fun _ => PDone)) []
  | _ => mkComponent [source_key] [result_key]
      (POp (Σ:=live_service) source_key (Read 0 0) (fun answer =>
        PProvide (Σ:=live_service) result_key (stored (observed_number answer)) PDone)) []
  end.

(** The provider's fiber is 0 and its provision is 1. The contributor and
    reader get fibers 2 and 3, since names and provision IDs share a counter. *)
Definition startup_prefix : list (@Label nat) :=
  [OInsert 0; LBegin 0; LStep 0; LStep 0; OInsert 1; OInsert 2; LBegin 2; LBegin 3].
Definition read_first := startup_prefix ++ [LStep 3; LStep 3; LStep 3; LStep 2; LStep 2].
Definition write_first := startup_prefix ++ [LStep 2; LStep 2; LStep 3; LStep 3; LStep 3].
Definition run_example := run_labels Nat.eq_dec live_service components (@init nat live_service nat).
Local Definition World := @State nat live_service nat.

Definition fiber_active_or_absent (s : World) n :=
  match fibers live_service s n with
  | Some f => match life live_service f with Active _ _ _ => true | _ => false end
  | None => true
  end.
Definition all_active (s : World) := forallb (fiber_active_or_absent s) (names live_service s).

Definition observe (word : list (@Label nat)) :=
  option_map (fun s =>
    (enabled Nat.eq_dec live_service components s, all_active s,
     option_map (fun b => (pid live_service b, bst live_service b)) (binds live_service s source_key),
     option_map (fun f => view_of live_service (life live_service f)) (fibers live_service s 3),
     option_map (bst live_service) (binds live_service s result_key)))
    (run_example word).

Theorem same_provider_and_capture_different_stored_answers :
  observe read_first = Some (false, true, Some (1, [contribution]), Some [(0, 1)], Some (stored 0)) /\
  observe write_first = Some (false, true, Some (1, [contribution]), Some [(0, 1)], Some (stored 7)).
Proof. split; vm_compute; reflexivity. Qed.

Lemma accepted_endpoint_is_quiet_and_failure_free word (s : World) :
  run_example word = Some s ->
  enabled Nat.eq_dec live_service components s = false -> all_active s = true ->
  quiet Nat.eq_dec live_service components s /\ NoFailed live_service s.
Proof.
  intros Run Disabled ActiveFibers.
  pose proof (wf_reachable Nat.eq_dec live_service components s word Run) as WellFormed.
  split.
  - intros n label Lifecycle.
    destruct (fibers live_service s n) as [f|] eqn:Found; [|eapply step_absent; eassumption].
    destruct (step Nat.eq_dec live_service components s label) as [next|] eqn:Step; [|reflexivity].
    exfalso. apply (proj2 (not_true_iff_false _) Disabled), existsb_exists.
    exists n. split; [exact (in_names Nat.eq_dec live_service components s n f WellFormed Found)|].
    apply existsb_exists. exists label. split; [exact Lifecycle|now rewrite Step].
  - intros n f error Located Failed.
    unfold all_active in ActiveFibers. apply forallb_forall with (x := n) in ActiveFibers;
      [|exact (in_names Nat.eq_dec live_service components s n f WellFormed Located)].
    unfold fiber_active_or_absent in ActiveFibers. now rewrite Located, Failed in ActiveFibers.
Qed.

Lemma terminal_observation_has_accepted_endpoint word provider captured answer :
  observe word = Some (false, true, provider, captured, answer) ->
  exists s, run_example word = Some s /\
    quiet Nat.eq_dec live_service components s /\ NoFailed live_service s.
Proof.
  unfold observe. destruct (run_example word) as [s|] eqn:Run; [|discriminate].
  cbn [option_map]. intro Observed. exists s. split; [reflexivity|].
  eapply accepted_endpoint_is_quiet_and_failure_free; [exact Run|congruence|congruence].
Qed.

Theorem both_accepted_schedules_end_quiet_without_failure :
  exists early late,
    run_example read_first = Some early /\ run_example write_first = Some late /\
    quiet Nat.eq_dec live_service components early /\ quiet Nat.eq_dec live_service components late /\
    NoFailed live_service early /\ NoFailed live_service late.
Proof.
  destruct same_provider_and_capture_different_stored_answers as [Early Late].
  destruct (terminal_observation_has_accepted_endpoint _ _ _ _ Early) as (early & First & QuietEarly & NoFailureEarly).
  destruct (terminal_observation_has_accepted_endpoint _ _ _ _ Late) as (late & Second & QuietLate & NoFailureLate).
  exists early, late. repeat split; assumption.
Qed.

Theorem contribution_and_live_read_are_not_covered :
  ~ Covers live_service components
    (contrib_meet nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec public_name (fun v => v)).
Proof.
  intro Coverage.
  assert (Write : OpAt live_service source_key (Contribute contribution) (body live_service (components 1)))
    by constructor.
  assert (ReadIt : OpAt live_service source_key (Read 0 0) (body live_service (components 2)))
    by constructor.
  apply (Coverage source_key (Contribute contribution) (Read 0 0)).
  unfold CoPair. exists 1, 2. auto.
Qed.

Print Assumptions same_provider_and_capture_different_stored_answers.
Print Assumptions both_accepted_schedules_end_quiet_without_failure.
Print Assumptions contribution_and_live_read_are_not_covered.

(** The same schedules agree when the startup operation reads frozen data. *)
Module FrozenSchedule.
  Definition sigma : Service :=
    FrozenContrib nat (Entry nat nat nat) (entry_eq_dec nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec).

  Definition table (id : nat) : @Component nat sigma nat :=
    match id with
    | 0 => mkComponent [] [source_key] (PProvide (Σ:=sigma) source_key (11, []) PDone) []
    | 1 => mkComponent [source_key] []
        (POp (Σ:=sigma) source_key (FrozenPut _ contribution) (fun _ => PDone)) []
    | _ => mkComponent [source_key] [result_key]
        (POp (Σ:=sigma) source_key (FrozenRead _) (fun answer =>
          PProvide (Σ:=sigma) result_key
            (match answer with Some value => value | None => 0 end, []) PDone)) []
    end.

  Definition observe (word : list (@Label nat)) :=
    option_map (fun (s : @State nat sigma nat) =>
      (enabled Nat.eq_dec sigma table s,
       option_map (fun b => (pid sigma b, bst sigma b)) (binds sigma s source_key),
       option_map (fun f => view_of sigma (life sigma f)) (fibers sigma s 3),
       option_map (bst sigma) (binds sigma s result_key)))
      (run_labels Nat.eq_dec sigma table (@init nat sigma nat) word).

  Theorem frozen_startup_reads_agree_across_both_schedules :
    observe read_first = Some (false, Some (1, (11, [contribution])), Some [(0, 1)], Some (11, [])) /\
    observe write_first = Some (false, Some (1, (11, [contribution])), Some [(0, 1)], Some (11, [])).
  Proof. split; vm_compute; reflexivity. Qed.
End FrozenSchedule.

Print Assumptions FrozenSchedule.frozen_startup_reads_agree_across_both_schedules.
