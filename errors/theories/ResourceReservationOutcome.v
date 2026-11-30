(** * Accounting across native acquisitions and detached reservations

    The reservation slot and the Core token are separate identifiers.
    A live success assigns a native token to its slot. A late success
    retains the slot and uses the compensation ledger. *)
From Stdlib Require Import List Bool PeanoNat Lia Wf_nat.
From Cordis Require Import Service Calculus Recovery Termination Progress.
From CordisErr Require Import Resource AsyncResourceReservation CoreLiveTokenFrame ResourceExactness.
From CordisErr Require Import AsyncResourceTermination AsyncResourceProgress.
Import ListNotations.

Section Outcome.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Local Notation Model := (@Managed K C S).
  Local Notation Step := (AsyncResourceReservation.next keq S program is_acq).
  Local Notation Run := (AsyncResourceReservation.run keq S program is_acq).
  Local Notation core s := (rcore S (native S s)).

  Definition stage_at (rows : list (Request K)) id : option Stage :=
    option_map status (nth_error rows id).

  Definition late_tick (id : nat) (label : @Label C) : nat :=
    match label with LateSuccess slot => if Nat.eqb slot id then 1 else 0 | _ => 0 end.

  Definition compensation_tick (id : nat) (label : @Label C) : nat :=
    match label with RecordCompensation slot _ => if Nat.eqb slot id then 1 else 0 | _ => 0 end.

  Fixpoint count_receipts (tick : @Label C -> nat) (history : list (@Label C)) : nat :=
    match history with [] => 0 | label :: rest => tick label + count_receipts tick rest end.

  Inductive slot_step (id : nat) : @Label C -> option Stage -> option Stage -> Prop :=
  | SlotSame label stage :
      late_tick id label = 0 -> compensation_tick id label = 0 ->
      slot_step id label stage stage
  | SlotReserve n : slot_step id (Reserve n) None (Some Pending)
  | SlotDetach label : slot_step id (Native label) (Some Pending) (Some Detached)
  | SlotCommit n token : slot_step id (LiveCommit id n) (Some Pending) (Some (Committed token))
  | SlotLiveRefusal n : slot_step id (LiveRefusal id n) (Some Pending) (Some Refused)
  | SlotDetachedRefusal : slot_step id (DetachedRefused id) (Some Detached) (Some Refused)
  | SlotLate : slot_step id (LateSuccess id) (Some Detached) (Some Owed)
  | SlotClaim : slot_step id (ClaimCompensation id) (Some Owed) (Some Releasing)
  | SlotCompensate leaked :
      slot_step id (RecordCompensation id leaked) (Some Releasing)
        (Some (if leaked then Leaked else Released)).

  Lemma slot_frame label id (edit : Request K -> option (Request K)) rows rows' :
    record_at id edit rows = Some rows' ->
    (forall other, id <> other ->
      late_tick other label = 0 /\ compensation_tick other label = 0) ->
    (forall r r', nth_error rows id = Some r -> edit r = Some r' ->
      slot_step id label (Some (status r)) (Some (status r'))) ->
    forall other, slot_step other label (stage_at rows other) (stage_at rows' other).
  Proof.
    intros Edited Foreign Local other. unfold stage_at.
    destruct (Nat.eq_dec id other) as [<-|Different].
    - apply record_at_selects in Edited as (r & r' & Before & Apply & After).
      rewrite Before, After. exact (Local r r' Before Apply).
    - rewrite (record_at_keeps_other_index id other _ _ _ Different Edited).
      destruct (Foreign other Different). now constructor.
  Qed.

  Lemma slot_detach n label rows id :
    slot_step id (Native label) (stage_at rows id) (stage_at (detach_at n rows) id).
  Proof.
    unfold stage_at, detach_at. rewrite nth_error_map.
    destruct (nth_error rows id) as [r|]; [|now constructor].
    cbn [option_map]. destruct (pending_at n r) eqn:Marked; cbn [set_stage status].
    - assert (Phase : status r = Pending).
      { unfold pending_at in Marked. now destruct (status r). }
      rewrite Phase. apply SlotDetach.
    - apply SlotSame; reflexivity.
  Qed.

  Lemma slot_append n rows (r : Request K) id :
    status r = Pending ->
    slot_step id (Reserve n) (stage_at rows id) (stage_at (rows ++ [r]) id).
  Proof.
    intro PendingPhase. unfold stage_at.
    destruct (Nat.lt_ge_cases id (length rows)) as [Present|Absent].
    - rewrite nth_error_app1 by exact Present. constructor; reflexivity.
    - rewrite (proj2 (nth_error_None rows id)) by lia.
      rewrite nth_error_app2 by lia.
      destruct (id - length rows) as [|[|offset]]; cbn [nth_error option_map].
      + rewrite PendingPhase. constructor.
      + constructor; reflexivity.
      + constructor; reflexivity.
  Qed.

  Lemma managed_slot_step (before after : Model) label id :
    Step before label = Some after ->
    slot_step id label (stage_at (requests S before) id) (stage_at (requests S after) id).
  Proof.
    intro Accepted. destruct label as [native_label|n|slot n|slot n|slot|slot|slot|slot leaked];
      cbn [next] in Accepted.
    - destruct (core_allowed keq S program is_acq before native_label); [|discriminate].
      destruct (rstep keq S program is_acq (native S before) native_label);
        cbn in Accepted; [|discriminate]. injection Accepted as <-.
      destruct native_label as [raw|]; [destruct raw|]; cbn [record_native requests];
        try solve [constructor; reflexivity]; apply slot_detach.
    - apply accepted_reserve_uses_fresh_slot in Accepted as (r & Rows & _ & Phase & _).
      rewrite Rows. now apply slot_append.
    - destruct (nth_error (requests S before) slot) as [r|] eqn:Selected; [|discriminate].
      destruct (live_commit_at keq S program is_acq (core before) n r) eqn:Allowed; [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep n))); [|discriminate].
      destruct (record_at slot _ _) as [rows|] eqn:Edited; cbn in Accepted; [|discriminate].
      injection Accepted as <-. cbn [requests]. eapply slot_frame; [exact Edited|auto|].
      intros old new At Change.
      assert (old = r) by congruence. subst old.
      injection Change as <-. cbn [set_stage status].
      assert (Phase : status r = Pending).
      { unfold live_commit_at, matching_acquisition_at, pending_at in Allowed.
        now destruct (status r) eqn:Phase. }
      rewrite Phase. constructor.
    - destruct (nth_error (requests S before) slot) as [r|] eqn:Selected; [|discriminate].
      destruct (live_refusal_at keq S program is_acq (core before) n r) eqn:Allowed; [|discriminate].
      destruct (rstep keq S program is_acq (native S before) (RCore (LStep n)));
        [|discriminate].
      destruct (record_at slot _ _) as [rows|] eqn:Edited; cbn in Accepted; [|discriminate].
      injection Accepted as <-. cbn [requests]. eapply slot_frame; [exact Edited|auto|].
      intros old new At Change.
      assert (old = r) by congruence. subst old.
      injection Change as <-. cbn [set_stage status].
      unfold live_refusal_at, matching_acquisition_at, pending_at in Allowed.
      destruct (status r); try discriminate. constructor.
    - unfold compensate in Accepted.
      destruct (record_at slot _ _) as [rows|] eqn:Edited; cbn in Accepted; [|discriminate].
      injection Accepted as <-. eapply slot_frame; [exact Edited|auto|].
      intros old new _ Change. cbn beta in Change. destruct (status old) eqn:Phase; try discriminate.
      injection Change as <-. constructor.
    - unfold compensate in Accepted.
      destruct (record_at slot _ _) as [rows|] eqn:Edited; cbn in Accepted; [|discriminate].
      injection Accepted as <-. eapply slot_frame; [exact Edited| |].
      + intros other Different. cbn [late_tick compensation_tick].
        now rewrite (proj2 (Nat.eqb_neq _ _) Different).
      + intros old new _ Change. cbn beta in Change. destruct (status old) eqn:Phase; try discriminate.
        injection Change as <-. constructor.
    - unfold compensate in Accepted.
      destruct (record_at slot _ _) as [rows|] eqn:Edited; cbn in Accepted; [|discriminate].
      injection Accepted as <-. eapply slot_frame; [exact Edited|auto|].
      intros old new _ Change. cbn beta in Change. destruct (status old) eqn:Phase; try discriminate.
      injection Change as <-. constructor.
    - unfold compensate in Accepted.
      destruct (record_at slot _ _) as [rows|] eqn:Edited; cbn in Accepted; [|discriminate].
      injection Accepted as <-. eapply slot_frame; [exact Edited| |].
      + intros other Different. cbn [late_tick compensation_tick].
        now rewrite (proj2 (Nat.eqb_neq _ _) Different).
      + intros old new _ Change. cbn beta in Change. destruct (status old) eqn:Phase; try discriminate.
        injection Change as <-. constructor.
  Qed.

  Definition late_phase (phase : option Stage) : nat :=
    match phase with Some (Owed | Releasing | Released | Leaked) => 1 | _ => 0 end.

  Definition compensated_phase (phase : option Stage) : nat :=
    match phase with Some (Released | Leaked) => 1 | _ => 0 end.

  Lemma slot_receipts id label before after :
    slot_step id label before after ->
    late_phase after = late_phase before + late_tick id label /\
    compensated_phase after = compensated_phase before + compensation_tick id label.
  Proof.
    intros Changed. destruct Changed; cbn [late_tick compensation_tick late_phase compensated_phase];
      try rewrite Nat.eqb_refl; try (split; lia).
    destruct leaked; cbn; auto.
  Qed.

  Lemma run_slot_receipts (before after : Model) history id :
    Run before history = Some after ->
    let start := stage_at (requests S before) id in
    let finish := stage_at (requests S after) id in
    late_phase finish = late_phase start + count_receipts (late_tick id) history /\
    compensated_phase finish = compensated_phase start +
      count_receipts (compensation_tick id) history.
  Proof.
    revert before. induction history as [|label rest IH]; intros before Accepted;
      cbn [run] in Accepted.
    - injection Accepted as <-. cbn [count_receipts]. split; lia.
    - destruct (Step before label) as [middle|] eqn:Move; [|discriminate].
      pose proof (managed_slot_step before middle label id Move) as Changed.
      destruct (slot_receipts _ _ _ _ Changed) as [LateStep CompensationStep].
      destruct (IH middle Accepted) as [LateRest CompensationRest].
      cbn [count_receipts]. split; lia.
  Qed.

  Theorem reservation_receipts (after : Model) history id :
    Run (initial S) history = Some after ->
    count_receipts (late_tick id) history = late_phase (stage_at (requests S after) id) /\
    count_receipts (compensation_tick id) history =
      compensated_phase (stage_at (requests S after) id).
  Proof.
    intros Accepted. destruct (run_slot_receipts (initial S) after history id Accepted) as [Late Compensated].
    cbn [initial requests stage_at nth_error option_map late_phase compensated_phase] in Late, Compensated.
    destruct id; cbn in Late, Compensated; auto.
  Qed.

  Lemma slot_commit_origin id label before after token :
    slot_step id label before after -> after = Some (Committed token) ->
    before = Some (Committed token) \/ exists n, label = LiveCommit id n.
  Proof. intros Changed After. destruct Changed; try discriminate; eauto. destruct leaked; discriminate. Qed.

  Lemma native_run_frame (first last : @RState K S C) labels :
    RInv keq S program is_acq first ->
    rrun_labels keq S program is_acq first labels = Some last ->
    RInv keq S program is_acq last /\
    forall token a, oplog S (rcore S first) token = Some a ->
      oplog S (rcore S last) token = Some a.
  Proof.
    revert first. induction labels as [|label rest IH]; intros first Inv Accepted;
      cbn [rrun_labels] in Accepted.
    - now injection Accepted as <-.
    - destruct (rstep keq S program is_acq first label) as [middle|] eqn:Move; [|discriminate].
      pose proof (rstep_core keq S program is_acq _ _ _ Move) as Core.
      pose proof (step_log_clock keq S program _ _ _ Core) as [_ Older].
      destruct (IH middle (rinv_step keq S program is_acq _ _ _ Inv Move) Accepted)
        as [Valid Kept].
      split; [exact Valid|]. intros token a At. apply Kept.
      rewrite Older by exact (proj1 (proj2 Inv) token a At). exact At.
  Qed.

  (** Only a successful native operation can create an operation journal entry. *)
  Lemma fresh_native_tagged (before after : @Calculus.State K S C) label token a :
    Calculus.step keq S program before label = Some after ->
    oplog S before token = None -> oplog S after token = Some a -> is_acq a = true ->
    exists actor, label = LStep actor /\ token = Calculus.next S before /\
      successful_acquisition_at keq S program is_acq before actor = true.
  Proof.
    intros Accepted Absent Written Tagged.
    assert (LoadingLabel : exists actor, label = LStep actor).
    { destruct label; try (now eexists).
      all: cbn [Calculus.step] in Accepted.
      all: repeat match type of Accepted with
        | context [match ?value with _ => _ end] => destruct value
        end; try discriminate.
      all: try (unfold undo_step in Accepted; repeat match type of Accepted with
        | context [match ?value with _ => _ end] => destruct value
        end; try discriminate).
      all: injection Accepted as <-; cbn in Written; congruence. }
    destruct LoadingLabel as [actor ->].
    cbn [Calculus.step] in Accepted.
    destruct (fibers S before actor) as [f|] eqn:At; [|discriminate].
    destruct (life S f) as [|P acc view| |] eqn:Life; try discriminate.
    destruct (may_step keq S program before actor P view); [|discriminate].
    injection Accepted as <-.
    destruct P as [| |key op continuation|key init body|child body].
    all: try solve [cbn [load_step] in Written;
      repeat match type of Written with
        | context [match ?value with _ => _ end] => destruct value
        end; cbn in Written; congruence].
    rewrite Recovery.load_step_op in Written.
    destruct (Recovery.op_binding keq S program before actor f key view) as [binding|] eqn:Binding;
      [|cbn in Written; congruence].
    destruct (Service.run op (Calculus.next S before) (bst S binding)) as [[[value inverse] result]|] eqn:Result;
      [|cbn in Written; congruence].
    cbn in Written. destruct (Nat.eqb_spec token (Calculus.next S before)) as [->|Other];
      [|congruence].
    injection Written as <-. exists actor. split; [reflexivity|]. split; [reflexivity|].
    unfold successful_acquisition_at, acquisition_at, succeeds.
    rewrite At, Life, Tagged, Binding. cbn [option_map]. now rewrite Result.
  Qed.

  Definition committed_slots (s : Model) : Prop :=
    forall id token, stage_at (requests S s) id = Some (Committed token) ->
      exists a, oplog S (core s) token = Some a /\ is_acq a = true.

  Lemma preserve_committed_slots (before after : Model) label :
    RInv keq S program is_acq (native S before) ->
    committed_slots before -> Step before label = Some after -> committed_slots after.
  Proof.
    intros Inv Records Accepted id token Phase.
    pose proof (managed_slot_step before after label id Accepted) as Changed.
    destruct (slot_commit_origin _ _ _ _ _ Changed Phase) as [Earlier|(actor & ->)].
    - destruct (Records id token Earlier) as (a & At & Tagged). exists a. split; [|exact Tagged].
      pose proof (next_projects keq S program is_acq label before after Accepted) as Native.
      exact (proj2 (native_run_frame _ _ _ Inv Native) token a At).
    - destruct (live_commit_journals_slot keq S program is_acq before after id actor Accepted)
        as (r & a & At & CommittedToken & Entry & Tagged).
      unfold stage_at in Phase. rewrite At in Phase. cbn in Phase.
      rewrite CommittedToken in Phase. injection Phase as <-. eauto.
  Qed.

  Definition distinct_commit_slots (s : Model) : Prop :=
    forall id other token,
      stage_at (requests S s) id = Some (Committed token) ->
      stage_at (requests S s) other = Some (Committed token) -> id = other.

  Lemma commit_is_old_or_fresh (before after : Model) label id token :
    Step before label = Some after ->
    stage_at (requests S after) id = Some (Committed token) ->
    stage_at (requests S before) id = Some (Committed token) \/
    (exists actor, label = LiveCommit id actor /\ token = Calculus.next S (core before)).
  Proof.
    intros Accepted Phase.
    pose proof (managed_slot_step before after label id Accepted) as Changed.
    destruct (slot_commit_origin _ _ _ _ _ Changed Phase) as [Earlier|(actor & ->)]; [now left|right].
    destruct (live_commit_journals_slot keq S program is_acq before after id actor Accepted) as (r & a & At & Assigned & _).
    exists actor. split; [reflexivity|].
    unfold stage_at in Phase. rewrite At in Phase. cbn in Phase.
    rewrite Assigned in Phase. congruence.
  Qed.

  Lemma preserve_distinct_commit_slots (before after : Model) label :
    RInv keq S program is_acq (native S before) ->
    committed_slots before -> distinct_commit_slots before ->
    Step before label = Some after -> distinct_commit_slots after.
  Proof.
    intros Inv Records Unique Accepted id other token First Second.
    destruct (commit_is_old_or_fresh _ _ _ _ _ Accepted First) as [OldFirst|[actor [Move Fresh]]];
      destruct (commit_is_old_or_fresh _ _ _ _ _ Accepted Second) as [OldSecond|[actor' [Move' Fresh']]].
    - eapply Unique; eassumption.
    - destruct (Records _ _ OldFirst) as (a & At & _).
      pose proof (proj1 (proj2 Inv) token a At). lia.
    - destruct (Records _ _ OldSecond) as (a & At & _).
      pose proof (proj1 (proj2 Inv) token a At). lia.
    - congruence.
  Qed.

  Theorem reservation_journal (after : Model) history :
    Run (initial S) history = Some after -> committed_slots after /\ distinct_commit_slots after.
  Proof.
    assert (ByRun : forall labels before,
      Run before labels = Some after ->
      RInv keq S program is_acq (native S before) ->
      committed_slots before -> distinct_commit_slots before ->
      committed_slots after /\ distinct_commit_slots after).
    { induction labels as [|label rest IH]; intros before Replay Inv Earlier Unique; cbn [run] in Replay.
      - now injection Replay as <-.
      - destruct (Step before label) as [middle|] eqn:Move; [|discriminate].
        apply (IH middle); [exact Replay| | |].
        + pose proof (next_projects keq S program is_acq label before middle Move) as Native.
          exact (proj1 (native_run_frame _ _ _ Inv Native)).
        + exact (preserve_committed_slots _ _ _ Inv Earlier Move).
        + exact (preserve_distinct_commit_slots _ _ _ Inv Earlier Unique Move). }
    intro Accepted. eapply ByRun; [exact Accepted| | |].
    - exact (rinv_reachable keq S program is_acq _ [] eq_refl).
    - intros id t. unfold stage_at. now destruct id.
    - intros id other t. unfold stage_at. now destruct id.
  Qed.

  Definition owns_native_journal (s : Model) : Prop :=
    forall token a, oplog S (core s) token = Some a -> is_acq a = true ->
      exists id, stage_at (requests S s) id = Some (Committed token).

  Lemma kept_committed_slot (before after : Model) label id token :
    Step before label = Some after ->
    stage_at (requests S before) id = Some (Committed token) ->
    stage_at (requests S after) id = Some (Committed token).
  Proof.
    intros Accepted Earlier. pose proof (managed_slot_step before after label id Accepted) as Slot.
    rewrite Earlier in Slot. now inversion Slot.
  Qed.

  Lemma preserve_journal_ownership (before after : Model) label :
    RInv keq S program is_acq (native S before) ->
    owns_native_journal before -> Step before label = Some after -> owns_native_journal after.
  Proof.
    intros Inv Owns Accepted token a Entry Tagged.
    pose proof (next_projects keq S program is_acq label before after Accepted) as Projects.
    destruct (oplog S (core before) token) as [old|] eqn:Previous.
    - pose proof (proj2 (native_run_frame _ _ _ Inv Projects) _ _ Previous) as StillThere.
      assert (old = a) by congruence. subst old.
      destruct (Owns token a Previous Tagged) as [id Assigned].
      exists id. eapply kept_committed_slot; eassumption.
    - assert (Short : length (projection label) <= 1) by (destruct label; cbn; lia).
      destruct (projection label) as [|raw [|extra rest]] eqn:Native; cbn [rrun_labels] in Projects.
      + injection Projects as Same. rewrite <- Same in Entry. congruence.
      + destruct (rstep keq S program is_acq (native S before) raw) as [middle|] eqn:Move;
          [|discriminate]. injection Projects as Same.
        assert (EntryMiddle : oplog S (rcore S middle) token = Some a) by now rewrite Same.
        pose proof (rstep_core keq S program is_acq _ _ _ Move) as Core.
        destruct (fresh_native_tagged _ _ _ _ _ Core Previous EntryMiddle Tagged)
          as (actor & Label & -> & Successful).
        assert (RawLabel : raw = RCore (LStep actor)).
        { destruct raw; cbn [rlabel] in Label; congruence. }
        subst raw.
        destruct (successful_tagged_step_is_named keq S program is_acq before label after actor
          Successful Accepted Native) as [id ->].
        destruct (live_commit_journals_slot keq S program is_acq before after id actor Accepted)
          as (r & operation & At & Assigned & _).
        exists id. unfold stage_at. rewrite At. cbn. now rewrite Assigned.
      + cbn [length] in Short. lia.
  Qed.

  Theorem native_journal_has_exact_reservation (after : Model) history :
    Run (initial S) history = Some after ->
    forall token a, oplog S (core after) token = Some a -> is_acq a = true ->
      exists! id, stage_at (requests S after) id = Some (Committed token).
  Proof.
    intro Accepted.
    assert (ByRun : forall labels before,
      Run before labels = Some after -> RInv keq S program is_acq (native S before) ->
      owns_native_journal before -> owns_native_journal after).
    { induction labels as [|label rest IH]; intros before Replay Inv Earlier; cbn [run] in Replay.
      - now injection Replay as <-.
      - destruct (Step before label) as [middle|] eqn:Move; [|discriminate].
        pose proof (next_projects keq S program is_acq label before middle Move) as Native.
        apply (IH middle Replay (proj1 (native_run_frame _ _ _ Inv Native))).
        eapply preserve_journal_ownership; eassumption. }
    assert (Owns : owns_native_journal after).
    { eapply ByRun; [exact Accepted| |].
      - exact (rinv_reachable keq S program is_acq _ [] eq_refl).
      - intros t a. discriminate. }
    intros token a Logged Tagged. destruct (Owns token a Logged Tagged) as [id Assigned].
    exists id. split; [exact Assigned|].
    intros other Other. eapply (proj2 (reservation_journal after history Accepted)); eassumption.
  Qed.

  Definition native_outcome_count (s : Model) id : nat :=
    match stage_at (requests S s) id with
    | Some (Committed token) => count_occ Nat.eq_dec (outcomes S (native S s)) token
    | _ => 0
    end.

  Definition reservation_outcome_count (s : Model) history id : nat :=
    native_outcome_count s id + count_receipts (compensation_tick id) history.

  Definition awaiting_compensation (s : Model) id : Prop :=
    stage_at (requests S s) id = Some Owed \/ stage_at (requests S s) id = Some Releasing.

  (** Every physically successful reservation at an uninstalled endpoint
      owns exactly one outcome, or still has compensation outstanding. *)
  Theorem settled_reservation_outcome (after : Model) history id :
    Run (initial S) history = Some after ->
    (forall n f, fibers S (core after) n = Some f -> is_installed S (life S f) = false) ->
    (exists token, stage_at (requests S after) id = Some (Committed token)) \/
      count_receipts (late_tick id) history = 1 ->
    reservation_outcome_count after history id = 1 \/
      (awaiting_compensation after id /\ reservation_outcome_count after history id = 0).
  Proof.
    intros Reached Unloaded Success.
    destruct (reservation_receipts after history id Reached) as [Late Compensated].
    unfold reservation_outcome_count, native_outcome_count. rewrite Compensated.
    destruct Success as [(token & Assigned)|Arrived].
    - rewrite Assigned. cbn [compensated_phase]. left. rewrite Nat.add_0_r.
      destruct (proj1 (reservation_journal after history Reached) id token Assigned) as (a & At & Tagged).
      eapply (all_unloaded_exact keq S program is_acq); [|exact Unloaded|exact At|exact Tagged].
      exact (run_projects keq S program is_acq history (initial S) after Reached).
    - rewrite Arrived in Late. unfold awaiting_compensation.
      destruct (stage_at (requests S after) id) as [[| | |tok| | | |]|]; cbn in Late; try discriminate;
        cbn [compensated_phase]; intuition.
  Qed.

  (** Once retirement has been requested for each installed fiber, quiet
      autonomous scheduling entails that all native fibers are uninstalled.
      The host still owes the result of any outstanding compensation. *)
  Corollary autonomous_retirement_accounts_for_reservations
      body_bound (rank : C -> nat) rank_bound (start : Model) prefix :
    (forall c, Bounded S body_bound (body S (program c))) ->
    (forall c d, Above S program c d -> rank c < rank d) ->
    (forall c, rank c <= rank_bound) ->
    Run (initial S) prefix = Some start ->
    Acc (autonomous_step keq S program is_acq) start /\
    forall suffix after,
      Run start suffix = Some after -> managed_quiet keq S program is_acq after ->
      (forall n f, fibers S (core after) n = Some f ->
        is_installed S (life S f) = true -> disposed S f = true) ->
      (forall n f, fibers S (core after) n = Some f -> is_installed S (life S f) = false) /\
      (forall id,
        (exists token, stage_at (requests S after) id = Some (Committed token)) \/
          count_receipts (late_tick id) (prefix ++ suffix) = 1 ->
        reservation_outcome_count after (prefix ++ suffix) id = 1 \/
          (awaiting_compensation after id /\ reservation_outcome_count after (prefix ++ suffix) id = 0)).
  Proof.
    intros BoundedBodies Ranked RankBound Prefix. split.
    - eapply autonomous_termination; eassumption.
    - intros suffix after Suffix Quiet Retiring.
      assert (Reached : Run (initial S) (prefix ++ suffix) = Some after).
      { rewrite run_append, Prefix. exact Suffix. }
      assert (Ranks : well_founded (fun dependent provider => Above S program provider dependent)).
      { apply (well_founded_lt_compat C (fun c => rank_bound - rank c)).
        intros dependent provider Edge. specialize (Ranked provider dependent Edge).
        pose proof (RankBound dependent). lia. }
      assert (Uninstalled : forall n f, fibers S (core after) n = Some f ->
        is_installed S (life S f) = false).
      { intros n f At. destruct (is_installed S (life S f)) eqn:Installed; [|reflexivity].
        pose proof (managed_quiet_has_no_disposed_fiber keq S program is_acq Ranks after n f
          (ex_intro _ (prefix ++ suffix) Reached) Quiet At) as Open.
        pose proof (Retiring n f At Installed) as Disposed. congruence. }
      split; [exact Uninstalled|].
      intros id Success. exact (settled_reservation_outcome after (prefix ++ suffix) id Reached Uninstalled Success).
  Qed.
End Outcome.

Print Assumptions reservation_receipts.
Print Assumptions reservation_journal.
Print Assumptions native_journal_has_exact_reservation.
Print Assumptions settled_reservation_outcome.
Print Assumptions autonomous_retirement_accounts_for_reservations.

Module OutcomeExample.
  Import AsyncResourceBoundary.Example.
  Definition awaiting_history : list (@Label Kind) :=
    CompensateExample.boot ++
    [Reserve 2; Native (RCore (ORestart 2)); Native (RCore (LUnloaded 2));
     Native (RCore (LBegin 2)); Reserve 2;
     LateSuccess 0; ClaimCompensation 0;
     Native (RCore (ODispose 2)); LiveCommit 1 2; Native (RCore (LDivert 2));
     Native (RFail 2); Native (RCore (LUnloaded 2)); Native (RCore (LRemove 2));
     Native (RCore (ODispose 0)); Native (RCore (LLeave 0)); Native (RCore (LUndo 0));
     Native (RCore (LUnloaded 0)); Native (RCore (LRemove 0))].
  Definition finished_history := awaiting_history ++ [RecordCompensation 0 false].

  Example counts_native_leak_and_detached_release_separately :
    match CompensateExample.enact (initial counter) awaiting_history,
          CompensateExample.enact (initial counter) finished_history with
    | Some awaiting, Some finished =>
        map status (@AsyncResourceReservation.requests nat Kind counter awaiting) = [Releasing; Committed 3] /\
        map status (@AsyncResourceReservation.requests nat Kind counter finished) = [Released; Committed 3] /\
        leaked counter (native counter finished) = [3] /\
        (forall n, fibers counter (rcore counter (native counter awaiting)) n = None /\
          fibers counter (rcore counter (native counter finished)) n = None) /\
        reservation_outcome_count counter awaiting awaiting_history 0 = 0 /\
        reservation_outcome_count counter awaiting awaiting_history 1 = 1 /\
        reservation_outcome_count counter finished finished_history 0 = 1 /\
        reservation_outcome_count counter finished finished_history 1 = 1
    | _, _ => False
    end.
  Proof.
    vm_compute. repeat split.
    all: match goal with index : nat |- _ => destruct index as [|[|[|rest]]] end; reflexivity.
  Qed.
End OutcomeExample.

Print Assumptions OutcomeExample.counts_native_leak_and_detached_release_separately.
