(** Native lifecycle transitions consume the Core termination measure.
    Reserving an eligible operation does not move Core, but consumes one
    of finitely many available reservations at that fixed Core state. *)
From Stdlib Require Import List Bool PeanoNat Lia Wf_nat.
From Cordis Require Import Prelude Service Calculus Preservation Termination.
From CordisErr Require Import Resource AsyncResourceReservation.
Import ListNotations.

Inductive autonomous_label {C : Type} : @AsyncResourceReservation.Label C -> Prop :=
| autonomous_core n label : In label (@lifecycle_labels C n) ->
    autonomous_label (Native (RCore label))
| autonomous_release_failure n : autonomous_label (Native (RFail n))
| autonomous_reserve n : autonomous_label (Reserve n).

Section AutonomousTermination.
  Context {K C : Type} (keq : forall x y : K, {x = y} + {x <> y}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Variable Kb : nat.
  Local Notation Model := (@Managed K C S).
  Local Notation State := (@Calculus.State K S C).
  Local Notation Step := (AsyncResourceReservation.next keq S program is_acq).
  Local Notation Inv := (Termination.TInv keq S program Kb).
  Local Notation CoreRel := (Termination.LStepRel keq S program Kb).

  Definition core (s : Model) := rcore S (native S s).

  Definition can_reserve s n :=
    match reserve_at keq S program is_acq (core s) n with
    | Some _ => negb (existsb (pending_at n) (requests S s))
    | None => false end.

  Definition reserve_debt s := length (filter (can_reserve s) (names S (core s))).

  Lemma filter_disables_exactly_one old new which (ns : list nat) :
    (forall actor, actor <> which -> new actor = old actor) ->
    old which = true -> new which = false ->
    NoDup ns -> In which ns ->
    Datatypes.S (length (filter new ns)) = length (filter old ns).
  Proof.
    intros Other Enabled Disabled Unique Inside.
    induction ns as [|n ns IH]; [contradiction|].
    inversion Unique as [|? ? Away Tail]; subst.
    destruct (Nat.eq_dec n which) as [->|Different].
    - assert (Same : filter new ns = filter old ns).
      { apply filter_ext_in. intros actor Here. apply Other. intro Eq. now subst actor. }
      cbn [filter]. now rewrite Enabled, Disabled, Same.
    - assert (Here : In which ns) by (destruct Inside; congruence).
      specialize (IH Tail Here). cbn [filter]. rewrite Other by exact Different.
      destruct (old n); cbn; lia.
  Qed.

  Lemma reserve_actor γ n r :
    reserve_at keq S program is_acq γ n = Some r ->
    exists f, fibers S γ n = Some f.
  Proof.
    unfold reserve_at. destruct (fibers S γ n) as [f|] eqn:Located; [eauto|discriminate].
  Qed.

  Theorem reserve_spends_one before after n :
    WF keq S program (core before) -> Step before (Reserve n) = Some after ->
    native S after = native S before /\ Datatypes.S (reserve_debt after) = reserve_debt before.
  Proof.
    intros WellFormed Accepted. cbn [AsyncResourceReservation.next] in Accepted.
    destruct (existsb (pending_at n) (requests S before)) eqn:Absent; [discriminate|].
    destruct (reserve_at keq S program is_acq (rcore S (native S before)) n) as [r|] eqn:Available;
      cbn [option_map] in Accepted; [|discriminate].
    change (reserve_at keq S program is_acq (core before) n = Some r) in Available.
    injection Accepted as <-. split; [reflexivity|].
    destruct (reserve_actor _ _ _ Available) as (f & Actor).
    destruct (reserve_at_records_pending keq S program is_acq _ _ _ Available) as (Waits & Owner).
    unfold reserve_debt. change (core (managed S (native S before) (requests S before ++ [r])))
      with (core before).
    apply filter_disables_exactly_one with (which := n).
    - intros actor Different. unfold can_reserve.
      change (core (managed S (native S before) (requests S before ++ [r]))) with (core before).
      destruct (reserve_at keq S program is_acq (core before) actor); [|reflexivity].
      cbn [requests]. rewrite existsb_app. cbn [existsb].
      assert (Unrelated : pending_at actor r = false).
      { unfold pending_at. now rewrite Waits, Owner, (proj2 (Nat.eqb_neq actor n) Different). }
      now rewrite Unrelated, !Bool.orb_false_r.
    - unfold can_reserve. now rewrite Available, Absent.
    - unfold can_reserve.
      change (core (managed S (native S before) (requests S before ++ [r]))) with (core before).
      assert (Present : pending_at n r = true).
      { unfold pending_at. now rewrite Waits, Owner, Nat.eqb_refl. }
      rewrite Available. cbn [requests]. rewrite existsb_app, Absent. cbn [existsb].
      now rewrite Present.
    - apply seq_NoDup.
    - apply in_seq. pose proof (wf_names keq S program (core before) WellFormed n f Actor). lia.
  Qed.

  Definition autonomous_step (after before : Model) : Prop :=
    exists label, autonomous_label label /\ Step before label = Some after.

  Lemma accepted_native_core before after l :
    Step before (Native l) = Some after ->
    Calculus.step keq S program (core before) (rlabel l) = Some (core after).
  Proof.
    intros Accepted.
    apply (next_projects keq S program is_acq) in Accepted.
    cbn [projection rrun_labels] in Accepted.
    destruct (rstep keq S program is_acq (native S before) l) as [native_after|] eqn:Raw;
      [|discriminate].
    injection Accepted as Exact. unfold core. rewrite <- Exact.
    now apply (rstep_core keq S program is_acq _ _ _ Raw).
  Qed.

  Hypothesis bounded : forall c, Bounded S Kb (body S (program c)).

  Theorem lift_native_accessibility γ :
    Acc CoreRel γ -> forall s, core s = γ -> Inv (core s) -> Acc autonomous_step s.
  Proof.
    intros Accessibility. induction Accessibility as [γ _ NativeIH].
    intros s Arc. remember (reserve_debt s) as debt eqn:Saved.
    revert s Arc Saved. induction debt using lt_wf_ind.
    intros s Native Saved Invariant. constructor.
    intros after (label & Autonomous & Accepted). destruct Autonomous.
    - apply accepted_native_core in Accepted. cbn [rlabel] in Accepted.
      apply (NativeIH (core after)); [|reflexivity|].
      + rewrite <- Native. split; [exact Invariant|]. now exists n, label.
      + eapply Termination.tinv_step; eassumption.
    - apply accepted_native_core in Accepted. cbn [rlabel] in Accepted.
      apply (NativeIH (core after)); [|reflexivity|].
      + rewrite <- Native. split; [exact Invariant|]. exists n, (LUndo n).
        split; [cbn [lifecycle_labels List.In]; tauto|exact Accepted].
      + eapply Termination.tinv_step; eassumption.
    - pose proof (t_wf keq S program Kb _ Invariant) as WellFormed.
      destruct (reserve_spends_one _ _ _ WellFormed Accepted) as (Physical & Spent).
      assert (Same : core after = core s) by (unfold core; now rewrite Physical).
      apply (H (reserve_debt after)); [lia|now rewrite Same|reflexivity|].
      now rewrite Same.
  Qed.

  Lemma native_run_preserves_invariant word before after :
    run_labels keq S program before word = Some after -> Inv before -> Inv after.
  Proof.
    revert before. induction word as [|label rest IH]; intros before Run InvBefore; cbn [run_labels] in Run.
    - now injection Run as <-.
    - destruct (Calculus.step keq S program before label) as [middle|] eqn:Move; [|discriminate].
      eapply IH; [exact Run|]. eapply Termination.tinv_step; eassumption.
  Qed.

  Variable rank : C -> nat.
  Variable rank_bound : nat.
  Hypothesis ranked : forall c c', Progress.Above S program c c' -> rank c < rank c'.
  Hypothesis ranks_bounded : forall c, rank c <= rank_bound.

  Theorem autonomous_termination word (s : Model) :
    AsyncResourceReservation.run keq S program is_acq (initial S) word = Some s ->
    Acc autonomous_step s.
  Proof.
    intros Accepted. apply (run_projects keq S program is_acq) in Accepted.
    apply (rrun_core keq S program is_acq) in Accepted.
    eapply lift_native_accessibility; [|reflexivity|].
    - eapply Termination.termination_reachable; eassumption.
    - eapply native_run_preserves_invariant; [exact Accepted|apply Termination.tinv_init].
  Qed.
End AutonomousTermination.

Print Assumptions reserve_spends_one.
Print Assumptions autonomous_termination.
