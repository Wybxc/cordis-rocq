(** A tracked load request remains distinct from a replacement load of the
    same Core fiber. Native commit consumes an exact live reservation, while
    successful completion after diversion or restart requires compensation. *)
From Stdlib Require Import List Bool PeanoNat RelationClasses Lia.
From Cordis Require Import Prelude Service Calculus Ordering Preservation Recovery.
From CordisErr Require Import Resource AsyncResourceBoundary.
Import ListNotations.

Inductive Stage := Pending | Detached | Refused | Committed (token : nat)
  | Owed | Releasing | Released | Leaked.
Record Request (K : Type) := request {
  requester : nat;
  key : K;
  provider : nat;
  status : Stage
}.
Arguments request {K}.
Arguments requester {K}.
Arguments key {K}.
Arguments provider {K}.
Arguments status {K}.

Definition set_stage {K} (r : Request K) s := request (requester r) (key r) (provider r) s.
Definition pending_at {K} n (r : Request K) :=
  match status r with Pending => Nat.eqb n (requester r) | _ => false end.

Section Model.
  Context {K C : Type} (keq : forall x y : K, {x = y} + {x <> y}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).

  Record Managed := managed { native : @RState K S C; requests : list (Request K) }.
  Definition initial := managed (rinit S) [].
  Inductive Label :=
  | Native (label : @RLabel C)
  | Reserve (n : nat)
  | LiveCommit (id actor : nat)
  | LiveRefusal (id actor : nat)
  | DetachedRefused (id : nat)
  | LateSuccess (id : nat)
  | ClaimCompensation (id : nat)
  | RecordCompensation (id : nat) (leaked : bool).

  (** The native operator can use either a captured dependency or a binding
      owned by the actor. Reserve and both live outcomes share that lookup. *)
  Definition acquisition_at (γ : @Calculus.State K S C) n : option (K * Op S * Binding S) :=
    match fibers S γ n with
    | Some f => match life S f with
      | Loading _ (POp k op _) _ w =>
        if is_acq op then option_map (fun b => (k, op, b))
          (Recovery.op_binding keq S program γ n f k w) else None
      | _ => None end
    | None => None end.

  Definition reserve_at (γ : @Calculus.State K S C) n : option (Request K) :=
    match fibers S γ n with
    | Some f => match life S f with
      | Loading _ _ _ w => if target_is keq S program γ n w then
          option_map (fun '(k, _, b) => request n k (pid S b) Pending) (acquisition_at γ n)
        else None
      | _ => None end
    | None => None end.

  Definition succeeds (γ : @Calculus.State K S C) op binding :=
    match Service.run op (Calculus.next S γ) (bst S binding) with
    | Some _ => true | None => false end.

  Definition successful_acquisition_at γ n :=
    match acquisition_at γ n with
    | Some (_, op, binding) => succeeds γ op binding
    | None => false end.

  Definition detach_at (n : nat) (rs : list (Request K)) :=
    map (fun r => if pending_at n r then set_stage r Detached else r) rs.

  Definition core_allowed s (label : @RLabel C) :=
    match label with
    | RCore (LStep n) => negb (existsb (pending_at n) (requests s)) &&
        negb (successful_acquisition_at (rcore S (native s)) n)
    | _ => true end.

  Definition record_native s (label : @RLabel C) after : Managed :=
    managed after (match label with
      | RCore (LDivert n) | RCore (ORestart n) => detach_at n (requests s)
      | _ => requests s
      end).

  Fixpoint record_at (id : nat) (f : Request K -> option (Request K)) rs : option (list (Request K)) :=
    match id, rs with
    | _, [] => None
    | O, r :: rest => option_map (fun next => next :: rest) (f r)
    | Datatypes.S id', r :: rest => option_map (cons r) (record_at id' f rest)
    end.

  (** A detached completion cannot enter this predicate even if a
      replacement loading iteration has the same native fiber and view. *)
  Definition matching_acquisition_at γ n (r : Request K) : option (Op S * Binding S) :=
    if pending_at n r then
      match acquisition_at γ n with
      | Some (k, op, b) => if keq k (key r) then
          if Nat.eqb (pid S b) (provider r) then Some (op, b) else None else None
      | None => None end
    else None.

  Definition live_commit_at γ n r :=
    match matching_acquisition_at γ n r with
    | Some (op, binding) => succeeds γ op binding
    | None => false end.

  (** A named live refusal is the resolved native operation's real failure.
      A host refusal of an otherwise successful fixed operation does not
      project to that operation's [LStep]. In [Async], a refused external
      preparation is instead unfolded to [PFail] before entering this model. *)
  Definition live_refusal_at γ n r :=
    match matching_acquisition_at γ n r with
    | Some (op, binding) => negb (succeeds γ op binding)
    | None => false end.

  Definition compensate s id f := option_map (managed (native s)) (record_at id f (requests s)).

  Definition next s label : option Managed :=
    match label with
    | Native l => if core_allowed s l then option_map (record_native s l) (rstep keq S program is_acq (native s) l) else None
    | Reserve n => if existsb (pending_at n) (requests s) then None else
        option_map (fun r => managed (native s) (requests s ++ [r])) (reserve_at (rcore S (native s)) n)
    | LiveCommit id n =>
        match nth_error (requests s) id with
        | Some r => if live_commit_at (rcore S (native s)) n r then
            match rstep keq S program is_acq (native s) (RCore (LStep n)) with
            | Some landed => option_map (managed landed) (record_at id
                (fun old => Some (set_stage old (Committed (Calculus.next S (rcore S (native s)))))) (requests s))
            | None => None
            end else None
        | None => None
        end
    | LiveRefusal id n => match nth_error (requests s) id with
        | Some r => if live_refusal_at (rcore S (native s)) n r then
            match rstep keq S program is_acq (native s) (RCore (LStep n)) with
            | Some abandoned => option_map (managed abandoned) (record_at id
                (fun old => Some (set_stage old Refused)) (requests s))
            | None => None
            end else None
        | None => None end
    | DetachedRefused id => compensate s id (fun r => match status r with
        | Detached => Some (set_stage r Refused) | _ => None end)
    | LateSuccess id => compensate s id (fun r => match status r with
        | Detached => Some (set_stage r Owed) | _ => None end)
    | ClaimCompensation id => compensate s id (fun r => match status r with
        | Owed => Some (set_stage r Releasing) | _ => None end)
    | RecordCompensation id leaked => compensate s id (fun r => match status r with
        | Releasing => Some (set_stage r (if leaked then Leaked else Released)) | _ => None end)
    end.

  Lemma raw_successful_acquisition_refused s n :
    successful_acquisition_at (rcore S (native s)) n = true ->
    next s (Native (RCore (LStep n))) = None.
  Proof.
    intro Acquiring. cbn [next core_allowed]. rewrite Acquiring.
    now destruct (existsb (pending_at n) (requests s)).
  Qed.

  Definition projection label : list (@RLabel C) :=
    match label with
    | Native l => [l]
    | LiveCommit _ n => [RCore (LStep n)]
    | LiveRefusal _ n => [RCore (LStep n)]
    | _ => [] end.

  Fixpoint run before labels :=
    match labels with
    | [] => Some before
    | label :: rest => match next before label with
       | Some middle => run middle rest | None => None end
    end.

  Lemma next_projects label before after : next before label = Some after ->
    rrun_labels keq S program is_acq (native before) (projection label) = Some (native after).
  Proof.
    destruct label; cbn [next projection rrun_labels].
    all: try solve [unfold compensate; destruct (record_at _ _ _); cbn; [now intros [= <-]|discriminate]].
    - destruct (core_allowed before label); [|discriminate].
      destruct (rstep keq S program is_acq (native before) label); cbn; [|discriminate].
      now intros [= <-].
    - destruct (existsb (pending_at n) (requests before)); [discriminate|].
      destruct (reserve_at (rcore S (native before)) n); cbn; [|discriminate].
      now intros [= <-].
    - destruct (nth_error (requests before) id) as [r|]; [|discriminate].
      destruct (live_commit_at (rcore S (native before)) actor r); [|discriminate].
      destruct (rstep keq S program is_acq (native before) (RCore (LStep actor))); [|discriminate].
      destruct (record_at id _ _); cbn; [now intros [= <-]|discriminate].
    - destruct (nth_error (requests before) id) as [r|]; [|discriminate].
      destruct (live_refusal_at (rcore S (native before)) actor r); [|discriminate].
      destruct (rstep keq S program is_acq (native before) (RCore (LStep actor))); [|discriminate].
      destruct (record_at id _ _); cbn; [now intros [= <-]|discriminate].
  Qed.

  Theorem successful_tagged_step_is_named before label after n :
    successful_acquisition_at (rcore S (native before)) n = true ->
    next before label = Some after -> projection label = [RCore (LStep n)] ->
    exists id, label = LiveCommit id n.
  Proof.
    intros Success Accepted Projects.
    destruct label as [raw|actor|ticket actor|ticket actor|ticket|ticket|ticket|ticket leak];
      cbn [projection] in Projects; try discriminate.
    - assert (Raw : raw = RCore (LStep n)) by congruence. subst raw.
      rewrite (raw_successful_acquisition_refused before n Success) in Accepted. discriminate.
    - assert (Actor : actor = n) by congruence. subst actor. now exists ticket.
    - assert (Actor : actor = n) by congruence. subst actor. cbn [next] in Accepted.
      destruct (nth_error (requests before) ticket) as [r|]; [|discriminate].
      unfold live_refusal_at, matching_acquisition_at in Accepted.
      destruct (pending_at n r); [|discriminate].
      destruct (acquisition_at (rcore S (native before)) n) as [[[k a] b]|] eqn:Head; [|discriminate].
      destruct (keq k (key r)); [|discriminate].
      destruct (Nat.eqb (pid S b) (provider r)); [|discriminate].
      unfold successful_acquisition_at in Success. rewrite Head in Success.
      cbn in Accepted. rewrite Success in Accepted. discriminate.
  Qed.

  Lemma rrun_labels_append start prefix suffix :
    rrun_labels keq S program is_acq start (prefix ++ suffix) =
    match rrun_labels keq S program is_acq start prefix with
    | Some middle => rrun_labels keq S program is_acq middle suffix
    | None => None end.
  Proof.
    revert start. induction prefix as [|label rest IH]; intro start; cbn; [reflexivity|].
    destruct (rstep keq S program is_acq start label); [apply IH|reflexivity].
  Qed.

  Theorem run_projects labels before after : run before labels = Some after ->
    rrun_labels keq S program is_acq (native before) (flat_map projection labels) = Some (native after).
  Proof.
    revert before. induction labels as [|l rest IH]; intros before H; cbn [run flat_map] in *;
      [now injection H as <-|].
    destruct (next before l) as [middle|] eqn:Move; [|discriminate].
    rewrite rrun_labels_append, (next_projects l before middle Move). now apply IH.
  Qed.

End Model.

Print Assumptions run_projects.
Print Assumptions successful_tagged_step_is_named.

Section ReceiptStages.
  Context {K C : Type} (keq : forall x y : K, {x = y} + {x <> y}).
  Context (S : Service) {program : C -> @Component K S C} (is_acq : Op S -> bool).
  Local Notation Step := (next keq S program is_acq).

  Lemma record_at_selects id f rows rows' :
    record_at (K := K) id f rows = Some rows' ->
    exists old new, nth_error rows id = Some old /\ f old = Some new /\ nth_error rows' id = Some new.
  Proof.
    revert rows rows'. induction id as [|i IH]; intros [|first rest] rows'; cbn; try discriminate.
    - destruct (f first) as [new|] eqn:Accepted; cbn; [|discriminate].
      intros [= <-]. exists first, new. auto.
    - destruct (record_at i f rest) as [new|] eqn:Accepted; cbn; [|discriminate].
      intros [= <-]. now apply IH.
  Qed.

  Lemma compensation_outcome_is_its_terminal_stage before id after leaked :
    Step before (RecordCompensation id leaked) = Some after ->
    exists r, nth_error (requests _ after) id = Some r /\ status r = if leaked then Leaked else Released.
  Proof.
    cbn [next compensate]. unfold compensate.
    destruct (record_at id _ _) as [rows'|] eqn:Updated; cbn [option_map]; [|discriminate].
    intros [= <-]. cbn [requests].
    apply record_at_selects in Updated as (old & new & _ & Changed & Found).
    destruct (status old); try discriminate. injection Changed as <-. eauto.
  Qed.

  Theorem no_immediate_second_compensation_outcome before id after leaked first :
    Step before (RecordCompensation id leaked) = Some after ->
    Step after (RecordCompensation id first) = None.
  Proof.
    intros Accepted. apply compensation_outcome_is_its_terminal_stage in Accepted as (r & Located & Final).
    destruct (Step after (RecordCompensation id first)) as [duplicate|] eqn:Attempt; [|reflexivity].
    cbn [next] in Attempt. unfold compensate in Attempt.
    destruct (record_at id _ _) as [rows'|] eqn:Updated; [|discriminate].
    apply record_at_selects in Updated as (old & new & Before & Changed & Found).
    rewrite Located in Before. injection Before as <-.
    rewrite Final in Changed. now destruct leaked.
  Qed.
End ReceiptStages.

Module CompensateExample.
  Definition tracked_requests := @requests.
  Import AsyncResourceBoundary.Example.
  Definition enact := run Nat.eq_dec counter programs is_acquire.
  Definition boot : list (@Label Kind) := map Native loading.
  Definition first := enact (initial counter) (boot ++ [Reserve 2]).
  Definition advance before rows := match before with Some s => enact s rows | None => None end.
  Definition second := advance first ([Native (RCore (ORestart 2)); Native (RCore (LUnloaded 2));
    Native (RCore (LBegin 2)); Reserve 2]).
  Definition compensated := advance second [LateSuccess 0; ClaimCompensation 0; RecordCompensation 0 true].

  Example restart_repeats_native_fiber_but_preserves_original_request :
    match first, second, compensated with
    | Some original, Some replacement, Some done =>
        fibers counter (rcore counter (native counter original)) 2 =
          fibers counter (rcore counter (native counter replacement)) 2 /\
        Calculus.next counter (rcore counter (native counter original)) =
          Calculus.next counter (rcore counter (native counter replacement)) /\
        map status (@tracked_requests nat Kind counter replacement) = [Detached; Pending] /\
        map status (@tracked_requests nat Kind counter done) = [Leaked; Pending] /\
        native counter done = native counter replacement /\
        leaked counter (native counter done) = []
    | _, _, _ => False
    end.
  Proof. vm_compute. repeat split. Qed.

  Example actual_divert_authorizes_only_a_late_compensation :
    advance first [LateSuccess 0] = None /\
    match advance first [Native (RCore (ODispose 2)); Native (RCore (LDivert 2));
      LateSuccess 0; ClaimCompensation 0; RecordCompensation 0 false] with
    | Some done =>
        map status (@tracked_requests nat Kind counter done) = [Released] /\
        oplog counter (rcore counter (native counter done)) 3 = None /\
        released counter (native counter done) = []
    | None => False
    end /\ advance compensated [RecordCompensation 0 false] = None.
  Proof. vm_compute. repeat split. Qed.
End CompensateExample.

Print Assumptions no_immediate_second_compensation_outcome.
Print Assumptions CompensateExample.restart_repeats_native_fiber_but_preserves_original_request.
Print Assumptions CompensateExample.actual_divert_authorizes_only_a_late_compensation.

Section TerminalConservation.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) {program : C -> @Component K S C} (is_acq : Op S -> bool).
  Local Notation Step := (next keq S program is_acq).
  Local Notation Run := (run keq S program is_acq).

  Definition terminal (r : Request K) := status r = Released \/ status r = Leaked.

  Lemma record_at_keeps_other_index id other f rows rows' :
    id <> other -> record_at (K := K) id f rows = Some rows' ->
    nth_error rows' other = nth_error rows other.
  Proof.
    revert other rows rows'. induction id as [|id IH]; intros [|other] [|first rest] rows' Different;
      cbn; try contradiction; try discriminate.
    - destruct (f first); cbn; [now intros [= <-]|discriminate].
    - destruct (record_at id f rest); cbn; [now intros [= <-]|discriminate].
    - destruct (record_at id f rest) as [suffix|] eqn:Run; cbn; [|discriminate].
      intros [= <-]. apply IH; [congruence|exact Run].
  Qed.

  Lemma rejected_value_kept id other f rows rows' r :
    nth_error rows other = Some r -> f r = None ->
    record_at (K := K) id f rows = Some rows' -> nth_error rows' other = Some r.
  Proof.
    intros Found Reject Update. destruct (Nat.eq_dec id other) as [->|Different].
    - apply record_at_selects in Update as (old & new & Found' & Apply & New).
      rewrite Found in Found'. injection Found' as <-. congruence.
    - now rewrite (record_at_keeps_other_index id other f rows rows' Different Update).
  Qed.

  Lemma detach_keeps_terminal n rows id r :
    nth_error rows id = Some r -> terminal r -> nth_error (detach_at n rows) id = Some r.
  Proof.
    intros Found [Done|Done]; unfold detach_at; rewrite nth_error_map, Found; cbn;
      unfold pending_at; now rewrite Done.
  Qed.

  Lemma accepted_step_keeps_terminal before label after id r :
    Step before label = Some after -> nth_error (requests S before) id = Some r ->
    terminal r -> nth_error (requests S after) id = Some r.
  Proof.
    intros Move Found Terminal. destruct label; cbn [next] in Move.
    all: try solve [unfold compensate in Move;
      destruct (record_at _ _ _) as [rows'|] eqn:Updated; cbn in Move; [|discriminate];
      injection Move as <-; cbn [requests]; eapply rejected_value_kept;
      [exact Found| |exact Updated]; destruct Terminal as [Done|Done]; now rewrite Done].
    - destruct (core_allowed keq S program is_acq before label); [|discriminate].
      destruct (rstep keq S program is_acq (native S before) label); cbn in Move; [|discriminate].
      injection Move as <-. destruct label as [core|]; [destruct core|]; cbn [record_native requests];
        try exact Found; now apply detach_keeps_terminal.
    - destruct (existsb (pending_at n) (requests S before)); [discriminate|].
      destruct (reserve_at keq S program is_acq (rcore S (native S before)) n); cbn in Move; [|discriminate].
      injection Move as <-. cbn [requests]. rewrite nth_error_app1; [exact Found|].
      apply nth_error_Some. congruence.
    - destruct (nth_error (requests S before) id0) as [used|] eqn:Using; [|discriminate].
      destruct (live_commit_at keq S program is_acq (rcore S (native S before)) actor used) eqn:Allowed;
        [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep actor)));
        [|discriminate].
      destruct (record_at id0 _ _) as [rows'|] eqn:Updated; cbn in Move; [|discriminate].
      injection Move as <-. cbn [requests].
      destruct (Nat.eq_dec id0 id) as [->|Different].
      + rewrite Found in Using. injection Using as <-. unfold live_commit_at, matching_acquisition_at, pending_at in Allowed.
        destruct Terminal as [Done|Done]; rewrite Done in Allowed; discriminate.
      + now rewrite (record_at_keeps_other_index id0 id _ _ _ Different Updated).
    - destruct (nth_error (requests S before) id0) as [used|] eqn:Using; [|discriminate].
      destruct (live_refusal_at keq S program is_acq (rcore S (native S before)) actor used) eqn:Allowed;
        [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep actor))); [|discriminate].
      destruct (record_at id0 _ _) as [rows'|] eqn:Updated; cbn in Move; [|discriminate].
      injection Move as <-. cbn [requests].
      destruct (Nat.eq_dec id0 id) as [->|Different].
      + rewrite Found in Using. injection Using as <-. unfold live_refusal_at, matching_acquisition_at, pending_at in Allowed.
        destruct Terminal as [Done|Done]; rewrite Done in Allowed; discriminate.
      + now rewrite (record_at_keeps_other_index id0 id _ _ _ Different Updated).
  Qed.

  Theorem accepted_suffix_keeps_terminal before history after id r :
    Run before history = Some after -> nth_error (requests S before) id = Some r ->
    terminal r -> nth_error (requests S after) id = Some r.
  Proof.
    revert before. induction history as [|label rest IH]; intros before Replay Found Terminal;
      cbn [run] in Replay; [now injection Replay as <-|].
    destruct (Step before label) as [middle|] eqn:Accepted; [|discriminate].
    eapply IH; [exact Replay|eapply accepted_step_keeps_terminal; eassumption|exact Terminal].
  Qed.

  Theorem no_later_compensation_outcome before id after leaked history later second :
    Step before (RecordCompensation id leaked) = Some after ->
    Run after history = Some later -> Step later (RecordCompensation id second) = None.
  Proof.
    intros Accepted Replay.
    apply compensation_outcome_is_its_terminal_stage in Accepted as (r & Found & Complete).
    assert (Terminal : terminal r) by (unfold terminal; destruct leaked; auto).
    pose proof (accepted_suffix_keeps_terminal _ _ _ _ _ Replay Found Terminal) as Kept.
    destruct (Step later (RecordCompensation id second)) as [next_state|] eqn:Repeat; [|reflexivity].
    cbn [next] in Repeat. unfold compensate in Repeat.
    destruct (record_at id _ _) as [rows'|] eqn:Updated; [|discriminate].
    apply record_at_selects in Updated as (old & new & Before & Changed & FoundNew).
    rewrite Kept in Before. injection Before as <-. destruct Terminal as [Done|Done]; rewrite Done in Changed; discriminate.
  Qed.
End TerminalConservation.

Print Assumptions no_later_compensation_outcome.

Section LiveCommitEvidence.
  Context {K C : Type} (keq : forall x y : K, {x = y} + {x <> y}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Local Notation State := (@Calculus.State K S C).

  Lemma acquisition_at_shape (γ : State) n k op binding :
    acquisition_at keq S program is_acq γ n = Some (k, op, binding) ->
    exists f κ acc w, fibers S γ n = Some f /\ life S f = Loading S (POp k op κ) acc w /\
      is_acq op = true /\ Recovery.op_binding keq S program γ n f k w = Some binding.
  Proof.
    unfold acquisition_at.
    destruct (fibers S γ n) as [f|] eqn:Fiber; [|discriminate].
    destruct (life S f) as [|p acc w| |] eqn:Life; try discriminate.
    destruct p as [| |source a κ| |]; try discriminate.
    destruct (is_acq a) eqn:Tagged; [|discriminate].
    destruct (Recovery.op_binding keq S program γ n f source w) as [b|] eqn:Resolved;
      cbn [option_map]; [|discriminate].
    intros [= <- <- <-]. now exists f, κ, acc, w.
  Qed.

  Lemma matching_acquisition_is_exact (γ : State) n r op binding :
    matching_acquisition_at keq S program is_acq γ n r = Some (op, binding) ->
    status r = Pending /\ requester r = n /\ exists f κ acc w,
      fibers S γ n = Some f /\ life S f = Loading S (POp (key r) op κ) acc w /\
      is_acq op = true /\ Recovery.op_binding keq S program γ n f (key r) w = Some binding /\
      pid S binding = provider r.
  Proof.
    unfold matching_acquisition_at.
    destruct (pending_at n r) eqn:PendingNow; [|discriminate].
    unfold pending_at in PendingNow.
    destruct (status r) eqn:PendingState; try discriminate.
    apply Nat.eqb_eq in PendingNow.
    destruct (acquisition_at keq S program is_acq γ n) as [[[k a] b]|] eqn:Head; [|discriminate].
    destruct (keq k (key r)) as [->|]; [|discriminate].
    destruct (Nat.eqb (pid S b) (provider r)) eqn:Pid; [|discriminate].
    intros [= <- <-]. apply Nat.eqb_eq in Pid.
    destruct (acquisition_at_shape _ _ _ _ _ Head) as (f & κ & acc & w & At & Body & Tagged & Bound).
    repeat split; [congruence|]. exists f, κ, acc, w. auto.
  Qed.

  Lemma live_commit_guard_has_native_preparation (γ : State) n r :
    live_commit_at keq S program is_acq γ n r = true ->
    status r = Pending /\ requester r = n /\ exists f a κ acc w binding value undo out,
      fibers S γ n = Some f /\ life S f = Loading S (POp (key r) a κ) acc w /\
      is_acq a = true /\ Recovery.op_binding keq S program γ n f (key r) w = Some binding /\
      pid S binding = provider r /\
      Service.run a (Calculus.next S γ) (bst S binding) = Some (value, undo, out).
  Proof.
    unfold live_commit_at, succeeds.
    destruct (matching_acquisition_at keq S program is_acq γ n r) as [[a binding]|] eqn:Same; [|discriminate].
    destruct (Service.run a (Calculus.next S γ) (bst S binding)) as [[[value undo] out]|] eqn:Prepared;
      [|discriminate]. intros _.
    destruct (matching_acquisition_is_exact _ _ _ _ _ Same) as (PendingState & Actor & f & κ & acc & w & Data).
    repeat split; try assumption. exists f, a, κ, acc, w, binding, value, undo, out. tauto.
  Qed.

  Lemma native_acquisition_stamps_journal_and_undo (γ : State) n f k a κ acc w binding value undo out :
    fibers S γ n = Some f -> life S f = Loading S (POp k a κ) acc w ->
    Recovery.op_binding keq S program γ n f k w = Some binding ->
    Service.run a (Calculus.next S γ) (bst S binding) = Some (value, undo, out) ->
    exists landed f', step keq S program γ (LStep n) = Some landed /\
      oplog S landed (Calculus.next S γ) = Some a /\
      fibers S landed n = Some f' /\ life S f' = Loading S (κ out)
        (UOp S k (pid S binding) (Calculus.next S γ) undo :: acc) w.
  Proof.
    intros Fiber LoadingState Resolved Result.
    apply op_binding_inputs in Resolved as (Binding & Selected).
    cbn [Calculus.step]. rewrite Fiber, LoadingState.
    cbn [may_step load_step]; cbn zeta.
    rewrite Selected, Binding, Nat.eqb_refl, Result.
    eexists. eexists. split; [reflexivity|]. split.
    - cbn [set_life set_fiber with_fibers bump log_op oplog with_binds]. now rewrite Nat.eqb_refl.
    - rewrite fibers_set_life, Nat.eqb_refl. split; reflexivity.
  Qed.

  Theorem accepted_live_commit_stamps_named_reservation before after id n :
    next keq S program is_acq before (LiveCommit id n) = Some after ->
    let γ := rcore S (native S before) in
    let tok := Calculus.next S γ in
    exists r f f' a κ acc w binding value undo out,
      nth_error (requests S before) id = Some r /\ status r = Pending /\ requester r = n /\
      fibers S γ n = Some f /\ life S f = Loading S (POp (key r) a κ) acc w /\
      is_acq a = true /\ Recovery.op_binding keq S program γ n f (key r) w = Some binding /\
      pid S binding = provider r /\
      Service.run a tok (bst S binding) = Some (value, undo, out) /\
      rstep keq S program is_acq (native S before) (RCore (LStep n)) = Some (native S after) /\
      nth_error (requests S after) id = Some (set_stage r (Committed tok)) /\
      oplog S (rcore S (native S after)) tok = Some a /\
      fibers S (rcore S (native S after)) n = Some f' /\
      life S f' = Loading S (κ out) (UOp S (key r) (provider r) tok undo :: acc) w.
  Proof.
    cbn [next]. set (γ := rcore S (native S before)).
    destruct (nth_error (requests S before) id) as [r|] eqn:Selected; [|discriminate].
    destruct (live_commit_at keq S program is_acq γ n r) eqn:Allowed; [|discriminate].
    apply live_commit_guard_has_native_preparation in Allowed
      as (PendingState & Actor & f & a & κ & acc & w & binding & value & undo & out & Fiber &
          Life & Acquire & Bound & Pid & Prepared).
    destruct (native_acquisition_stamps_journal_and_undo γ n f (key r) a κ acc w
      binding value undo out Fiber Life Bound Prepared)
      as (landed & f' & Real & Journal & Retained & UndoItem).
    assert (Executed : rstep keq S program is_acq (native S before) (RCore (LStep n)) =
      Some (mkR S landed (released S (native S before)) (leaked S (native S before)))).
    { cbn [rstep]. fold γ. now rewrite Real. }
    rewrite Executed.
    destruct (record_at id _ _) as [rows'|] eqn:Updated; cbn [option_map]; [|discriminate].
    intros [= <-]. cbn [requests native rcore].
    apply record_at_selects in Updated as (old & updated & Old & Change & Replace).
    rewrite Selected in Old. injection Old as <-. injection Change as <-.
    rewrite Pid in UndoItem.
    exists r, f, f', a, κ, acc, w, binding, value, undo, out. repeat split; try assumption; congruence.
  Qed.
  Corollary live_commit_journals_slot before after id n :
    next keq S program is_acq before (LiveCommit id n) = Some after ->
    exists r a, nth_error (requests S after) id = Some r /\
      status r = Committed (Calculus.next S (rcore S (native S before))) /\
      oplog S (rcore S (native S after)) (Calculus.next S (rcore S (native S before))) = Some a /\
      is_acq a = true.
  Proof.
    intros Accepted. apply accepted_live_commit_stamps_named_reservation in Accepted.
    cbn zeta in Accepted.
    destruct Accepted as (r & f & f' & a & κ & acc & w & binding & value & undo & out &
      _ & _ & _ & _ & _ & Tagged & _ & _ & _ & _ & Updated & Journal & _).
    exists (set_stage r (Committed (Calculus.next S (rcore S (native S before))))), a.
    repeat split; assumption.
  Qed.
End LiveCommitEvidence.

Print Assumptions accepted_live_commit_stamps_named_reservation.
Print Assumptions live_commit_journals_slot.

Section NativeOutcomeEvidence.
  Context {K C : Type} (keq : forall x y : K, {x = y} + {x <> y}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).

  Theorem accepted_disposed_commit_keeps_native_diversion before after id n :
    next keq S program is_acq before (LiveCommit id n) = Some after ->
    let γ := rcore S (native S before) in
    (exists f, fibers S γ n = Some f /\ disposed S f = true) ->
    exists diverted,
      step keq S program (rcore S (native S after)) (LDivert n) = Some diverted /\
      popped S is_acq diverted n = Some (Calculus.next S γ).
  Proof.
    intro Accepted. cbn zeta. intros (known & Known & Disposed).
    apply accepted_live_commit_stamps_named_reservation in Accepted.
    cbn zeta in Accepted.
    destruct Accepted as (r & f & f' & a & κ & acc & w & binding & value & undo & out &
      Named & PendingState & Actor & Fiber & Life & Acquire & Bound & Pid &
      Prepared & ExactStep & Updated & Journal & Retained & UndoItem).
    rewrite Fiber in Known. injection Known as <-.
    destruct (disposed_acquisition_can_land_then_divert keq S program is_acq
      (rcore S (native S before)) n f (key r) a κ acc w binding value undo out
      Fiber Disposed Life Bound Prepared Acquire)
      as (landed & diverted & current & Land & Clock & Log & Actor' & Shape & Stale & Diverted & Popped).
    apply rstep_core in ExactStep. cbn [rlabel] in ExactStep.
    rewrite Land in ExactStep. injection ExactStep as Same. rewrite <- Same.
    now exists diverted.
  Qed.

  Lemma native_refusal_enters_unloading (γ : @Calculus.State K S C) n f k a κ acc w b :
    fibers S γ n = Some f -> life S f = Loading S (POp k a κ) acc w ->
    Recovery.op_binding keq S program γ n f k w = Some b ->
    Service.run a (Calculus.next S γ) (bst S b) = None ->
    exists failed f', step keq S program γ (LStep n) = Some failed /\
      oplog S failed = oplog S γ /\ fibers S failed n = Some f' /\
      life S f' = Unloading S acc w (Some EOp).
  Proof.
    intros Fiber LoadingState Resolved Refusal.
    apply op_binding_inputs in Resolved as (Bound & Selected).
    cbn [Calculus.step]. rewrite Fiber, LoadingState.
    cbn [may_step load_step]; cbn zeta. rewrite Selected, Bound, Nat.eqb_refl, Refusal.
    eexists. eexists. split; [reflexivity|]. split; [reflexivity|].
    rewrite fibers_set_life, Nat.eqb_refl. split; reflexivity.
  Qed.

  Theorem accepted_live_refusal_enters_native_failure before after id n :
    next keq S program is_acq before (LiveRefusal id n) = Some after ->
    exists r, nth_error (requests S before) id = Some r /\ status r = Pending /\ requester r = n /\
      rstep keq S program is_acq (native S before) (RCore (LStep n)) = Some (native S after) /\
      nth_error (requests S after) id = Some (set_stage r Refused) /\
      oplog S (rcore S (native S after)) = oplog S (rcore S (native S before)) /\
      released S (native S after) = released S (native S before) /\
      leaked S (native S after) = leaked S (native S before) /\
      exists f acc w, fibers S (rcore S (native S after)) n = Some f /\
        life S f = Unloading S acc w (Some EOp).
  Proof.
    cbn [next]. set (γ := rcore S (native S before)).
    destruct (nth_error (requests S before) id) as [r|] eqn:Selected; [|discriminate].
    destruct (live_refusal_at keq S program is_acq γ n r) eqn:Allowed; [|discriminate].
    unfold live_refusal_at, succeeds in Allowed.
    destruct (matching_acquisition_at keq S program is_acq γ n r) as [[a b]|] eqn:Same; [|discriminate].
    destruct (Service.run a (Calculus.next S γ) (bst S b)) eqn:RefusedOp; [discriminate|].
    destruct (matching_acquisition_is_exact keq S program is_acq γ n r a b Same)
      as (PendingState & Owner & f & κ & acc & w & At & Body & Tagged & Bound & Pid).
    destruct (native_refusal_enters_unloading γ n f (key r) a κ acc w b At Body Bound RefusedOp)
      as (failed & f' & Failure & Journal & Retained & Shape).
    assert (Executed : rstep keq S program is_acq (native S before) (RCore (LStep n)) =
      Some (mkR S failed (released S (native S before)) (leaked S (native S before)))).
    { cbn [rstep]. fold γ. now rewrite Failure. }
    unfold γ in Executed. rewrite Executed.
    destruct (record_at id _ _) as [rows'|] eqn:Updated; cbn [option_map]; [|discriminate].
    intros [= <-]. cbn [requests native rcore released leaked].
    apply record_at_selects in Updated as (old & updated & Old & Change & Replace).
    rewrite Selected in Old. injection Old as <-. injection Change as <-.
    exists r. repeat split; try assumption. now exists f', acc, w.
  Qed.
End NativeOutcomeEvidence.

Module LiveExamples.
  Import AsyncResourceBoundary.Example CompensateExample.
  Definition statuses (s : @Managed nat Kind counter) := map status (@tracked_requests nat Kind counter s).

  Example a_disposed_request_commits_before_diversion_then_uses_native_undo :
    advance first [Native (RCore (LStep 2))] = None /\ advance first [LiveCommit 0 0] = None /\
    match advance first [Native (RCore (ODispose 2)); LiveCommit 0 2;
          Native (RCore (LDivert 2)); Native (RFail 2); Native (RCore (LUnloaded 2))] with
    | Some final => statuses final = [Committed 3] /\
        oplog counter (rcore counter (native counter final)) 3 = Some tt /\
        leaked counter (native counter final) = [3] /\
        advance (Some final) [LateSuccess 0] = None
    | None => False end.
  Proof. vm_compute. repeat split. Qed.

  Example live_refusal_cannot_turn_success_into_retry :
    advance first [LiveRefusal 0 2] = None.
  Proof. vm_compute. reflexivity. Qed.
End LiveExamples.

Print Assumptions accepted_disposed_commit_keeps_native_diversion.
Print Assumptions accepted_live_refusal_enters_native_failure.
Print Assumptions LiveExamples.a_disposed_request_commits_before_diversion_then_uses_native_undo.
Print Assumptions LiveExamples.live_refusal_cannot_turn_success_into_retry.

Module OwnedExamples.
  Local Notation counter := AsyncResourceBoundary.Example.counter.
  Local Notation raw := (fun label : @Calculus.Label unit => Native (RCore label)).

  Definition owned_program (Σ : Service) seed acquire (_ : unit) : @Component nat Σ unit :=
    @mkComponent nat Σ unit [] [0] (@PProvide nat Σ unit 0 seed
      (@POp nat Σ unit 0 acquire (fun _ => PDone))) [].

  Definition boot := [raw (OInsert tt); raw (LBegin 0); raw (LStep 0)].
  Definition owned_step := next Nat.eq_dec counter (owned_program counter 0 tt) (fun _ => true).
  Definition owned_run := run Nat.eq_dec counter (owned_program counter 0 tt) (fun _ => true).

  Example own_service_acquisition_uses_its_named_reservation :
    match owned_run (initial counter) boot with
    | None => False
    | Some ready =>
        owned_step ready (raw (LStep 0)) = None /\ owned_step ready (raw (LDivert 0)) = None /\
        match owned_step ready (Reserve 0) with
        | None => False
        | Some reserved => requests counter reserved = [request 0 0 1 Pending] /\
            owned_step reserved (raw (LStep 0)) = None /\
            match owned_step reserved (LiveCommit 0 0) with
            | None => False
            | Some landed => requests counter landed = [request 0 0 1 (Committed 2)] /\
                oplog counter (rcore counter (native counter landed)) 2 = Some tt /\
                option_map (bst counter) (binds counter (rcore counter (native counter landed)) 0) = Some 1
            end
        end
    end.
  Proof. vm_compute. repeat split. Qed.

  Definition refusing_counter : Service :=
    {| St := nat; st_eq := eq; st_eq_equiv := eq_equivalence;
       Op := unit; Out := unit; Service.run := fun _ _ _ => None |}.
  Definition refusing_step := next Nat.eq_dec refusing_counter (owned_program refusing_counter 0 tt) (fun _ => true).
  Definition refusing_run := run Nat.eq_dec refusing_counter (owned_program refusing_counter 0 tt) (fun _ => true).

  Example own_service_native_refusal_needs_no_restart_or_journal_entry :
    match refusing_run (initial refusing_counter) boot with
    | None => False
    | Some ready => match refusing_step ready (Reserve 0), refusing_step ready (raw (LStep 0)) with
      | Some pending, Some raw_failure => refusing_step pending (raw (LStep 0)) = None /\
          match refusing_step pending (LiveRefusal 0 0) with
          | Some failed => native refusing_counter failed = native refusing_counter raw_failure /\
              requests refusing_counter failed = [request 0 0 1 Refused] /\
              oplog refusing_counter (rcore refusing_counter (native refusing_counter failed)) 2 = None /\
              option_map (life refusing_counter) (fibers refusing_counter (rcore refusing_counter (native refusing_counter failed)) 0) =
                Some (Unloading refusing_counter [UProv refusing_counter 0 1] [] (Some EOp))
          | None => False end
      | _, _ => False end
    end.
  Proof. vm_compute. repeat split. Qed.

  Definition unresolved (_ : unit) : @Component nat counter unit :=
    @mkComponent nat counter unit [] [] (@POp nat counter unit 0 tt (fun _ => PDone)) [].
  Definition unresolved_run := run Nat.eq_dec counter unresolved (fun _ => true).
  Definition unresolved_step := next Nat.eq_dec counter unresolved (fun _ => true).

  Example an_unresolved_tagged_head_keeps_native_failure :
    match unresolved_run (initial counter) [raw (OInsert tt); raw (LBegin 0)] with
    | Some ready => unresolved_step ready (Reserve 0) = None /\
        match unresolved_step ready (raw (LStep 0)) with
        | Some failed => option_map (life counter) (fibers counter (rcore counter (native counter failed)) 0) =
            Some (Unloading counter [] [] (Some EUnresolved))
        | None => False end
    | None => False end.
  Proof. vm_compute. repeat split. Qed.
End OwnedExamples.

Print Assumptions OwnedExamples.own_service_acquisition_uses_its_named_reservation.
Print Assumptions OwnedExamples.own_service_native_refusal_needs_no_restart_or_journal_entry.
Print Assumptions OwnedExamples.an_unresolved_tagged_head_keeps_native_failure.

Section NativeLoadContinuity.
  Context {K C : Type} (keq : forall x y : K, {x = y} + {x <> y}).
  Context (S : Service) (program : C -> @Component K S C).
  Local Notation State := (@Calculus.State K S C).

  Definition load_identity (γ : State) n :=
    option_map (fun f => (comp S f, parent S f, life S f)) (fibers S γ n).

  Lemma loaded_identity_ignores_disposal γ n f b m :
    fibers S γ n = Some f ->
    load_identity (set_fiber S γ n (mkFiber S (comp S f) (parent S f) b (life S f))) m =
      load_identity γ m.
  Proof.
    intro Actor. unfold load_identity, set_fiber, with_fibers, fupd; cbn.
    destruct (Nat.eqb_spec m n) as [->|]; [now rewrite Actor|reflexivity].
  Qed.

  Lemma loaded_identity_kept_by_other_life γ base n f l m :
    m <> n -> fibers S base m = fibers S γ m ->
    load_identity (set_life S base n f l) m = load_identity γ m.
  Proof.
    intros Different Fibers. unfold load_identity. rewrite fibers_set_life.
    destruct (Nat.eqb_spec m n); [contradiction|now rewrite Fibers].

  Qed.

  Lemma loaded_identity_is_immutable_during_other_core_steps γ γ' ℓ m fm p acc w :
    WF keq S program γ -> step keq S program γ ℓ = Some γ' ->
    fibers S γ m = Some fm -> life S fm = Loading S p acc w ->
    ℓ <> LStep m -> ℓ <> LDivert m -> ℓ <> ORestart m ->
    load_identity γ' m = load_identity γ m.
  Proof.
    intros WellFormed Move Located LoadingLife NotStep NotDivert NotRestart.
    pose proof (wf_names keq S program γ WellFormed m fm Located) as Fresh.
    assert (NotFresh : m <> Calculus.next S γ) by lia.
    assert (FreshBit : (m =? Calculus.next S γ) = false) by now apply Nat.eqb_neq.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in Move.
    - destruct (conflict keq S program γ c); [discriminate|]. injection Move as <-.
      unfold load_identity. cbn. unfold fupd. now rewrite FreshBit.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate]. injection Move as <-.
      now apply loaded_identity_ignores_disposal.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [[err|]| | |] eqn:Life; try discriminate. injection Move as <-.
      apply loaded_identity_kept_by_other_life; [|reflexivity].
      intros ->. rewrite Located in Actor. injection Actor as <-. congruence.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [[err|]| | |] eqn:Life; try discriminate.
      destruct (target S program γ n); [|discriminate]. injection Move as <-.
      apply loaded_identity_kept_by_other_life; [|reflexivity].
      intros ->. rewrite Located in Actor. injection Actor as <-. congruence.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [|P acc' w'| |] eqn:Life; try discriminate.
      destruct (may_step keq S program γ n P w'); [|discriminate]. injection Move as <-.
      assert (Different : m <> n) by congruence.
      unfold load_identity.
      rewrite (load_step_other_fiber keq S program γ n f P acc' w' m Different NotFresh). reflexivity.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [|P acc' w'| |] eqn:Life; try discriminate.
      destruct (target_is keq S program γ n w'); [discriminate|]. injection Move as <-.
      apply loaded_identity_kept_by_other_life; [congruence|reflexivity].
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [| |acc' w'|] eqn:Life; try discriminate.
      destruct (target_is keq S program γ n w'); [discriminate|]. injection Move as <-.
      apply loaded_identity_kept_by_other_life; [|reflexivity].
      intros ->. rewrite Located in Actor. injection Actor as <-. congruence.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [| | |[|u acc'] w' err] eqn:Life; try discriminate.
      destruct (held S γ n (u :: acc')); [discriminate|].
      destruct (undo_step_shape keq S γ γ' n f u acc' w' err Move) as (base & -> & Frame).
      apply loaded_identity_kept_by_other_life; [|now rewrite Frame].
      intros ->. rewrite Located in Actor. injection Actor as <-. congruence.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [| | |[|[| |child] acc'] w' err] eqn:Life; try discriminate.
      destruct (fibers S γ child) as [g|] eqn:Child; [|discriminate].
      destruct (held S γ n (USpawn S child :: acc') || disposed S g); [discriminate|].
      injection Move as <-. now apply loaded_identity_ignores_disposal.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [| | |[|u acc'] w' err] eqn:Life; try discriminate. injection Move as <-.
      apply loaded_identity_kept_by_other_life; [|reflexivity].
      intros ->. rewrite Located in Actor. injection Actor as <-. congruence.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [| | |] eqn:Life; try discriminate.
      destruct (disposed S f && negb (has_child S γ n)); [|discriminate]. injection Move as <-.
      unfold load_identity. cbn. unfold fupd. destruct (Nat.eqb_spec m n) as [->|]; [|reflexivity].
      rewrite Located in Actor. injection Actor as <-. congruence.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (life S f) as [| |acc' w'|] eqn:Life; try discriminate.
      destruct (nth_error (reacts S (program (comp S f))) i); [|discriminate].
      destruct (disposed S f || conflict keq S program γ c); [discriminate|]. injection Move as <-.
      apply loaded_identity_kept_by_other_life.
      + intros ->. rewrite Located in Actor. injection Actor as <-. congruence.
      + cbn. unfold fupd. now rewrite FreshBit.
    - destruct (fibers S γ n) as [f|] eqn:Actor; [|discriminate].
      destruct (disposed S f); [discriminate|].
      destruct (life S f); try discriminate; injection Move as <-;
        (apply loaded_identity_kept_by_other_life; [congruence|reflexivity]).
  Qed.
End NativeLoadContinuity.

Print Assumptions loaded_identity_is_immutable_during_other_core_steps.

Section ReservationProvenance.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Local Notation Step := (next keq S program is_acq).
  Local Notation Run := (run keq S program is_acq).

  Definition distinct_pending_requests (rows : list (Request K)) : Prop :=
    forall i j a b, nth_error rows i = Some a -> nth_error rows j = Some b ->
      status a = Pending -> status b = Pending -> requester a = requester b -> i = j.

  Lemma update_does_not_create_pending slot found edit rows rows' r :
    record_at (K := K) slot edit rows = Some rows' ->
    (forall old new, edit old = Some new -> status new <> Pending) ->
    nth_error rows' found = Some r -> status r = Pending -> nth_error rows found = Some r.
  Proof.
    intros Update NonPending Found PendingState.
    destruct (Nat.eq_dec slot found) as [->|Other].
    - apply record_at_selects in Update as (old & new & Previous & Changed & Updated).
      rewrite Found in Updated. injection Updated as <-.
      contradiction (NonPending _ _ Changed PendingState).
    - now rewrite <- (record_at_keeps_other_index slot found _ _ _ Other Update).
  Qed.

  Lemma detachment_does_not_create_pending actor (rows : list (Request K)) id r :
    nth_error (detach_at actor rows) id = Some r ->
    status r = Pending -> nth_error rows id = Some r.
  Proof.
    unfold detach_at. rewrite nth_error_map.
    destruct (nth_error rows id) as [old|]; cbn [option_map]; [|discriminate].
    destruct (pending_at actor old); intros [= <-] PendingState; [discriminate|reflexivity].
  Qed.

  Lemma nonreserve_preserves_pending_origin before label after id r :
    (forall n, label <> Reserve n) -> Step before label = Some after ->
    nth_error (requests S after) id = Some r -> status r = Pending ->
    nth_error (requests S before) id = Some r.
  Proof.
    intros NotReserve Move Found PendingState. destruct label; cbn [next] in Move.
    all: try solve [unfold compensate in Move;
      destruct (record_at _ _ _) as [rows'|] eqn:Updated; cbn in Move; [|discriminate];
      injection Move as <-; cbn [requests] in Found;
      eapply update_does_not_create_pending; [exact Updated| |exact Found|exact PendingState];
      intros old new Changed IsPending; cbn beta in Changed; destruct (status old); try discriminate; injection Changed as <-;
      cbn [set_stage status] in IsPending; try discriminate; destruct leaked; discriminate].
    - destruct (core_allowed keq S program is_acq before label); [|discriminate].
      destruct (rstep keq S program is_acq (native S before) label); cbn in Move; [|discriminate].
      injection Move as <-. destruct label as [core|]; [destruct core|]; cbn [record_native requests] in Found;
        try exact Found; eapply detachment_does_not_create_pending; eassumption.
    - contradiction (NotReserve n eq_refl).
    - destruct (nth_error (requests S before) id0) as [used|]; [|discriminate].
      destruct (live_commit_at keq S program is_acq (rcore S (native S before)) actor used);
        [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep actor))); [|discriminate].
      destruct (record_at id0 _ _) as [rows'|] eqn:Updated; cbn in Move; [|discriminate].
      injection Move as <-. cbn [requests] in Found.
      eapply update_does_not_create_pending; [exact Updated| |exact Found|exact PendingState].
      intros old new [= <-]. discriminate.
    - destruct (nth_error (requests S before) id0) as [used|]; [|discriminate].
      destruct (live_refusal_at keq S program is_acq (rcore S (native S before)) actor used);
        [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep actor))); [|discriminate].
      destruct (record_at id0 _ _) as [rows'|] eqn:Updated; cbn in Move; [|discriminate].
      injection Move as <-. cbn [requests] in Found.
      eapply update_does_not_create_pending; [exact Updated| |exact Found|exact PendingState].
      intros old new [= <-]. discriminate.
  Qed.

  Lemma reserve_at_records_pending (γ : @Calculus.State K S C) n r :
    reserve_at keq S program is_acq γ n = Some r -> status r = Pending /\ requester r = n.
  Proof.
    unfold reserve_at. destruct (fibers S γ n) as [f|]; [|discriminate].
    destruct (life S f) as [|p acc w| |]; try discriminate.
    destruct (target_is keq S program γ n w); [|discriminate].
    destruct (acquisition_at keq S program is_acq γ n) as [[[k a] b]|]; cbn [option_map];
      [now intros [= <-]|discriminate].
  Qed.

  Lemma accepted_reserve_uses_fresh_slot before after n :
    Step before (Reserve n) = Some after ->
    exists r, requests S after = requests S before ++ [r] /\
      nth_error (requests S after) (length (requests S before)) = Some r /\
      status r = Pending /\ requester r = n /\
      existsb (pending_at n) (requests S before) = false.
  Proof.
    cbn [next]. destruct (existsb (pending_at n) (requests S before)) eqn:Available; [discriminate|].
    destruct (reserve_at keq S program is_acq (rcore S (native S before)) n) as [r|] eqn:Authentic;
      [|discriminate]. cbn. intros [= <-].
    apply reserve_at_records_pending in Authentic as [PendingState Owner].
    exists r. split; [reflexivity|]. split; [|auto].
    cbn. now rewrite nth_error_app2, Nat.sub_diag by lia.
  Qed.

  Theorem accepted_step_keeps_distinct_pending before label after :
    Step before label = Some after -> distinct_pending_requests (requests S before) ->
    distinct_pending_requests (requests S after).
  Proof.
    intros Move Unique i j a b Left Right PendingA PendingB SameOwner.
    destruct label eqn:Label; try solve [eapply Unique;
      [eapply nonreserve_preserves_pending_origin; [|exact Move|exact Left|exact PendingA]; discriminate|
       eapply nonreserve_preserves_pending_origin; [|exact Move|exact Right|exact PendingB]; discriminate|
       exact PendingA|exact PendingB|exact SameOwner]].
    apply accepted_reserve_uses_fresh_slot in Move as (added & Appended & New & PendingNew & OwnerNew & Available).
    assert (Prev : forall idx row, nth_error (requests S after) idx = Some row ->
       nth_error (requests S before) idx = Some row \/
       idx = length (requests S before) /\ row = added).
    { intros idx row Found. rewrite Appended in Found.
      destruct (Nat.lt_ge_cases idx (length (requests S before))) as [Old|Fresh].
      - left. now rewrite nth_error_app1 in Found by assumption.
      - right. rewrite nth_error_app2 in Found by assumption.
        destruct (idx - length (requests S before)) eqn:AtTail;
          [split; [lia|now injection Found]|].
        cbn in Found. rewrite nth_error_nil in Found. discriminate. }
    assert (NoPrevious : forall idx row, nth_error (requests S before) idx = Some row ->
        status row = Pending -> requester row = n -> False).
    { intros idx row Found PendingState Act.
      assert (Seen : existsb (pending_at n) (requests S before) = true).
      { apply existsb_exists. exists row. split; [eapply nth_error_In; exact Found|].
        unfold pending_at. now rewrite PendingState, Act, Nat.eqb_refl. }
      congruence. }
    destruct (Prev _ _ Left) as [OldA|[-> ->]]; destruct (Prev _ _ Right) as [OldB|[-> ->]].
    - eapply Unique; eassumption.
    - exfalso. eapply NoPrevious; [exact OldA|exact PendingA|congruence].
    - exfalso. eapply NoPrevious; [exact OldB|exact PendingB|congruence].
    - reflexivity.
  Qed.

  Theorem accepted_history_has_one_pending_request_per_fiber history after :
    Run (initial S) history = Some after -> distinct_pending_requests (requests S after).
  Proof.
    assert (From : forall history before after,
      Run before history = Some after -> distinct_pending_requests (requests S before) ->
      distinct_pending_requests (requests S after)).
    { intros labels. induction labels as [|label rest IH]; intros before finish Replay Unique; cbn [run] in Replay.
      - now injection Replay as <-.
      - destruct (Step before label) as [middle|] eqn:Move; [|discriminate].
        eapply IH; [exact Replay|eapply accepted_step_keeps_distinct_pending; eassumption]. }
    intros Replay. eapply From; [exact Replay|].
    intros [|i] j a b Absent; discriminate.
  Qed.
End ReservationProvenance.

Print Assumptions accepted_reserve_uses_fresh_slot.
Print Assumptions accepted_history_has_one_pending_request_per_fiber.

Section PendingContinuity.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Local Notation Step := (next keq S program is_acq).

  Lemma native_seal_changes_pending_slot before after label id r :
    (label = LDivert (requester r) \/ label = ORestart (requester r)) ->
    Step before (Native (RCore label)) = Some after -> nth_error (requests S before) id = Some r ->
    status r = Pending -> nth_error (requests S after) id = Some (set_stage r Detached).
  Proof.
    intros [-> | ->]; cbn [next core_allowed];
      destruct (rstep keq S program is_acq (native S before) _) as [result|]; cbn [option_map];
      try discriminate; intros [= <-] Found PendingState; cbn [record_native requests];
      unfold detach_at; rewrite nth_error_map, Found; cbn [option_map];
      unfold pending_at; now rewrite PendingState, Nat.eqb_refl.
  Qed.

  Lemma pending_slot_excludes_raw_operation before after id r :
    Step before (Native (RCore (LStep (requester r)))) = Some after ->
    nth_error (requests S before) id = Some r -> status r = Pending -> False.
  Proof.
    intros Move Found PendingState.
    assert (Seen : existsb (pending_at (requester r)) (requests S before) = true).
    { apply existsb_exists. exists r. split; [eapply nth_error_In; exact Found|].
      unfold pending_at. now rewrite PendingState, Nat.eqb_refl. }
    cbn [next core_allowed] in Move. now rewrite Seen in Move.
  Qed.

  Lemma retained_pending_excludes_load_exit before after label id r projected :
    Step before label = Some after -> projection label = [projected] ->
    distinct_pending_requests (requests S before) ->
    nth_error (requests S before) id = Some r -> nth_error (requests S after) id = Some r ->
    status r = Pending ->
    rlabel projected <> LStep (requester r) /\ rlabel projected <> LDivert (requester r) /\
    rlabel projected <> ORestart (requester r).
  Proof.
    intros Move Projects Unique Found Retained PendingState.
    destruct label as [raw|actor|ticket actor|ticket actor|ticket|ticket|ticket|ticket leak];
      cbn [projection] in Projects; try discriminate.
    - injection Projects as <-. destruct raw as [raw|actor]; cbn [rlabel]; [|split; [discriminate|split; discriminate]].
      split.
      + intros ->. eapply pending_slot_excludes_raw_operation; eassumption.
      + assert (NotSeal : ~ (raw = LDivert (requester r) \/ raw = ORestart (requester r))).
        { intro Seals. pose proof (native_seal_changes_pending_slot _ _ _ id r Seals Move Found PendingState) as Closed.
          rewrite Retained in Closed. injection Closed as Same.
          pose proof (f_equal status Same) as Stage. cbn [set_stage status] in Stage. congruence. }
        tauto.
    - injection Projects as <-. cbn [rlabel]. split; [|split; discriminate].
      intros [= SameActor].
      apply accepted_live_commit_stamps_named_reservation in Move. cbn zeta in Move.
      destruct Move as (used & f & f' & a & κ & acc & w & binding & value & undo & out &
        Named & PendingUsed & Owner & Fiber & Body & Acquire & Binding & Pid & Result &
        Logged & Updated & Journal & RetainedFiber & Load).
      assert (SameSlot : ticket = id) by (eapply Unique; [exact Named|exact Found|exact PendingUsed|exact PendingState|congruence]).
      rewrite SameSlot, Retained in Updated. rewrite SameSlot, Found in Named. injection Named as <-.
      injection Updated as Equal. pose proof (f_equal status Equal) as Stage.
      cbn [set_stage status] in Stage. congruence.
    - injection Projects as <-. cbn [rlabel].
      apply accepted_live_refusal_enters_native_failure in Move as
        (used & Named & PendingUsed & Owner & Executed & Updated & Journal & Released & Leaked & Failed).
      assert (Different : actor <> requester r).
      { intro SameActor.
        assert (SameSlot : ticket = id) by (eapply Unique;
          [exact Named|exact Found|exact PendingUsed|exact PendingState|congruence]).
        rewrite SameSlot, Retained in Updated. rewrite SameSlot, Found in Named. injection Named as <-.
        injection Updated as Equal. pose proof (f_equal status Equal) as Stage.
        cbn [set_stage status] in Stage. congruence. }
      repeat split; congruence.
  Qed.

  Theorem live_reservation_keeps_exact_loading_identity_before_its_outcome before after label id r f body acc w :
    Step before label = Some after -> distinct_pending_requests (requests S before) ->
    nth_error (requests S before) id = Some r -> nth_error (requests S after) id = Some r ->
    status r = Pending ->
    let γ := rcore S (native S before) in
    WF keq S program γ -> fibers S γ (requester r) = Some f -> life S f = Loading S body acc w ->
    load_identity S (rcore S (native S after)) (requester r) = load_identity S γ (requester r).
  Proof.
    intros Move Unique Found Retained PendingState. cbn zeta. intros WellFormed Actor Body.
    pose proof (next_projects keq S program is_acq label before after Move) as NativeStep.
    destruct (projection label) as [|projected [|tail rest]] eqn:Projected.
    - cbn [rrun_labels] in NativeStep. now injection NativeStep as <-.
    - pose proof (retained_pending_excludes_load_exit before after label id r projected
        Move Projected Unique Found Retained PendingState) as (NoStep & NoDivert & NoRestart).
      cbn [rrun_labels] in NativeStep.
      destruct (rstep keq S program is_acq (native S before) projected) as [result|] eqn:Native;
      [|discriminate]. injection NativeStep as <-.
      apply rstep_core in Native.
      eapply loaded_identity_is_immutable_during_other_core_steps; eassumption.
    - destruct label as [l| | | | | | |]; discriminate.
  Qed.
End PendingContinuity.

Print Assumptions live_reservation_keeps_exact_loading_identity_before_its_outcome.

Section PendingHistories.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Local Notation Step := (next keq S program is_acq).
  Local Notation Run := (run keq S program is_acq).

  Lemma record_at_keeps_length idx (edit : Request K -> option (Request K)) before after :
    record_at idx edit before = Some after -> length before = length after.
  Proof.
    revert before after. induction idx as [|idx IH]; intros [|r rest] after; cbn; try discriminate.
    - destruct (edit r); cbn; [now intros [= <-]|discriminate].
    - destruct (record_at idx edit rest) as [changed|] eqn:Update; cbn; [|discriminate].
      intros [= <-]. cbn. now rewrite (IH _ _ Update).
  Qed.

  Lemma accepted_step_does_not_shrink_slots before label after :
    Step before label = Some after -> length (requests S before) <= length (requests S after).
  Proof.
    intro Accepted. destruct label; cbn [next] in Accepted.
    all: try solve [unfold compensate in Accepted;
      destruct (record_at _ _ _) as [rows'|] eqn:Updated; cbn in Accepted; [|discriminate];
      injection Accepted as <-; cbn [requests]; rewrite <- (record_at_keeps_length _ _ _ _ Updated);
      apply Nat.le_refl].
    - destruct (core_allowed keq S program is_acq before label); [|discriminate].
      destruct (rstep keq S program is_acq (native S before) label); [|discriminate].
      injection Accepted as <-. destruct label as [raw|]; [destruct raw|]; cbn [record_native requests];
        try apply Nat.le_refl; unfold detach_at; rewrite length_map; apply Nat.le_refl.
    - apply accepted_reserve_uses_fresh_slot in Accepted as (r & Rows & _).
      rewrite Rows, length_app. lia.
    - destruct (nth_error (requests S before) id) as [r|]; [|discriminate].
      destruct (live_commit_at keq S program is_acq (rcore S (native S before)) actor r); [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep actor))); [|discriminate].
      destruct (record_at _ _ _) as [rows'|] eqn:Updated; cbn in Accepted; [|discriminate].
      injection Accepted as <-. cbn [requests]. rewrite <- (record_at_keeps_length _ _ _ _ Updated). lia.
    - destruct (nth_error (requests S before) id) as [r|]; [|discriminate].
      destruct (live_refusal_at keq S program is_acq (rcore S (native S before)) actor r); [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep actor))); [|discriminate].
      destruct (record_at _ _ _) as [rows'|] eqn:Updated; cbn in Accepted; [|discriminate].
      injection Accepted as <-. cbn [requests]. rewrite <- (record_at_keeps_length _ _ _ _ Updated). lia.
  Qed.

  Lemma pending_endpoint_slot_has_same_origin before history after id r :
    Run before history = Some after -> id < length (requests S before) ->
    nth_error (requests S after) id = Some r -> status r = Pending ->
    nth_error (requests S before) id = Some r.
  Proof.
    revert before. induction history as [|label rest IH]; intros before Replay Borne Found Waits;
      cbn [run] in Replay; [now injection Replay as <-|].
    destruct (Step before label) as [middle|] eqn:Accepted; [|discriminate].
    pose proof (accepted_step_does_not_shrink_slots before label middle Accepted) as SlotLength.
    pose proof (IH middle Replay ltac:(lia) Found Waits) as StillPending.
    destruct label; try solve [eapply nonreserve_preserves_pending_origin;
      [|exact Accepted|exact StillPending|exact Waits]; discriminate].
    apply accepted_reserve_uses_fresh_slot in Accepted as (added & Rows & _).
    rewrite Rows, nth_error_app1 in StillPending by assumption. exact StillPending.
  Qed.

  Lemma run_append before prefix suffix : Run before (prefix ++ suffix) =
    match Run before prefix with Some middle => Run middle suffix | None => None end.
  Proof.
    revert before. induction prefix as [|label rest IH]; intros before; cbn; [reflexivity|].
    destruct (Step before label); [apply IH|reflexivity].
  Qed.

  Theorem pending_reservation_keeps_its_original_loading_across_history prefix before history after id r f body acc w :
    Run (initial S) prefix = Some before -> Run before history = Some after ->
    id < length (requests S before) -> nth_error (requests S after) id = Some r -> status r = Pending ->
    fibers S (rcore S (native S before)) (requester r) = Some f -> life S f = Loading S body acc w ->
    load_identity S (rcore S (native S after)) (requester r) =
      load_identity S (rcore S (native S before)) (requester r).
  Proof.
    revert prefix before f. induction history as [|label suffix IH];
      intros prefix before f Reached Replay Born PendingAfter Waits Actor Body;
      cbn [run] in Replay; [now injection Replay as <-|].
    destruct (Step before label) as [middle|] eqn:Accepted; [|discriminate].
    pose proof (accepted_step_does_not_shrink_slots _ _ _ Accepted) as SlotLength.
    assert (StillBorn : id < length (requests S middle)) by lia.
    pose proof (pending_endpoint_slot_has_same_origin _ _ _ _ _ Replay StillBorn PendingAfter Waits) as FoundMiddle.
    pose proof (pending_endpoint_slot_has_same_origin _ [label] _ _ _
      ltac:(cbn [run]; now rewrite Accepted) Born FoundMiddle Waits) as FoundBefore.
    pose proof (accepted_history_has_one_pending_request_per_fiber keq S program is_acq prefix before Reached) as Unique.
    pose proof (run_projects keq S program is_acq prefix (initial S) before Reached) as CoreReached.
    cbn [initial native] in CoreReached.
    pose proof (rwf_reachable keq S program is_acq _ _ CoreReached) as WellFormed.
    pose proof (live_reservation_keeps_exact_loading_identity_before_its_outcome keq S program is_acq
      before middle label id r f body acc w Accepted Unique FoundBefore FoundMiddle Waits WellFormed Actor Body) as Same.
    assert (MiddleHistory : Run (initial S) (prefix ++ [label]) = Some middle).
    { rewrite run_append, Reached. cbn [run]. now rewrite Accepted. }
    pose proof Same as Shape. unfold load_identity in Shape. rewrite Actor in Shape.
    destruct (fibers S (rcore S (native S middle)) (requester r)) as [current|] eqn:Current; [|discriminate].
    cbn [option_map] in Shape. injection Shape as _ _ SameLife.
    rewrite <- Same. eapply IH; [exact MiddleHistory|exact Replay|exact StillBorn|exact PendingAfter|exact Waits|exact Current|].
    now rewrite SameLife.
  Qed.
End PendingHistories.

Print Assumptions pending_reservation_keeps_its_original_loading_across_history.

Section CompensationCompletion.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Local Notation Step := (next keq S program is_acq).

  Lemma record_at_can_update id (edit : Request K -> option (Request K)) rows r updated :
    nth_error rows id = Some r -> edit r = Some updated ->
    exists rows', record_at id edit rows = Some rows'.
  Proof.
    revert rows. induction id as [|id IH]; intros [|first rest] At Changes; cbn in *; try discriminate.
    - injection At as <-. rewrite Changes. eexists; reflexivity.
    - destruct (IH rest At Changes) as [tail Updated]. rewrite Updated. eexists; reflexivity.
  Qed.

  Theorem late_compensation_has_a_single_terminal_receipt before acquired id leak :
    Step before (LateSuccess id) = Some acquired ->
    exists claimed completed,
      Step acquired (ClaimCompensation id) = Some claimed /\
      Step claimed (RecordCompensation id leak) = Some completed /\
      native S completed = native S before /\
      forall suffix later another,
        run keq S program is_acq completed suffix = Some later ->
        Step later (RecordCompensation id another) = None.
  Proof.
    intros Acquired. pose proof Acquired as Wrote. cbn [next] in Wrote. unfold compensate in Wrote.
    destruct (record_at id _ _) as [owed|] eqn:OwedEdit; cbn [option_map] in Wrote; [|discriminate].
    injection Wrote as <-. apply record_at_selects in OwedEdit as (old & due & Previous & Arrival & OwedAt).
    cbn beta in Arrival. destruct (status old); try discriminate. injection Arrival as <-.
    set (due := set_stage old Owed) in OwedAt.
    set (claim := fun r : Request K => match status r with
      | Owed => Some (set_stage r Releasing) | _ => None end).
    assert (ClaimDue : claim due = Some (set_stage due Releasing)) by reflexivity.
    destruct (record_at_can_update id claim owed due _ OwedAt ClaimDue) as (releasing & ClaimEdit).
    pose proof ClaimEdit as ClaimState. apply record_at_selects in ClaimState as (owed' & claimed & OwedAt' & ClaimReceipt & ClaimedAt).
    rewrite OwedAt in OwedAt'. injection OwedAt' as <-.
    rewrite ClaimDue in ClaimReceipt. injection ClaimReceipt as <-.
    set (claimed := set_stage due Releasing) in ClaimedAt.
    set (complete := fun r : Request K => match status r with
      | Releasing => Some (set_stage r (if leak then Leaked else Released)) | _ => None end).
    assert (FinishClaim : complete claimed = Some (set_stage claimed (if leak then Leaked else Released))) by reflexivity.
    destruct (record_at_can_update id complete releasing claimed _ ClaimedAt FinishClaim) as (terminal_rows & FinishEdit).
    exists (managed S (native S before) releasing), (managed S (native S before) terminal_rows).
    assert (ClaimAccepted : Step (managed S (native S before) owed) (ClaimCompensation id) =
        Some (managed S (native S before) releasing)).
    { cbn [next]. unfold compensate. cbn [native requests]. change (option_map (managed S (native S before)) (record_at id claim owed) =
        Some (managed S (native S before) releasing)).
      now rewrite ClaimEdit. }
    assert (FinishAccepted : Step (managed S (native S before) releasing) (RecordCompensation id leak) =
        Some (managed S (native S before) terminal_rows)).
    { cbn [next]. unfold compensate. cbn [native requests]. change (option_map (managed S (native S before)) (record_at id complete releasing) =
        Some (managed S (native S before) terminal_rows)).
      now rewrite FinishEdit. }
    split; [exact ClaimAccepted|]. split; [exact FinishAccepted|]. split; [reflexivity|].
    intros suffix later another Replay. eapply no_later_compensation_outcome; eassumption.
  Qed.
End CompensationCompletion.

Print Assumptions late_compensation_has_a_single_terminal_receipt.
