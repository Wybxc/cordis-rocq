(** Termination of Intersect lifecycle and guarded expiry after external
    admission and lifecycle inputs stop. *)
From Stdlib Require Import List Bool PeanoNat Lia Permutation Wf_nat.
From Cordis Require Import Service Calculus Termination.
From Cordis Require Import Ext.Intersect Ext.IntersectLive Ext.InvocationIntersect
  Ext.InvocationHolds Ext.InvocationOutcomes.
Import ListNotations.

Section Scheduler.
  Context {K : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) {C E : Type} (program : C -> @IComponent K S C E).

  Local Notation State := (@InvocationState K S C).
  Local Notation Step := (invocation_step keq S program).
  Local Notation Reachable := (invocation_reachable keq S program).

  Definition expiry_debt (s : State) :=
    length (admitted S s) - length (outcome_ids S s).

  Definition scheduler_step (after before : State) : Prop :=
    (exists n label, In label (@lifecycle_labels C n) /\ Step before (Core label) = Some after) \/
    (exists child, Step before (Expire child) = Some after).

  Definition scheduler_quiet (s : State) := forall after, ~ scheduler_step after s.

  Lemma core_keeps_expiry_debt before label after :
    Step before (Core label) = Some after -> expiry_debt after = expiry_debt before.
  Proof.
    intros Accepted.
    pose proof (step_records_only_its_terminal_child keq S program before (Core label) after Accepted)
      as Outcomes. cbn [terminal_child] in Outcomes.
    cbn [invocation_step] in Accepted.
    destruct (core_allowed S before label); [|discriminate].
    unfold expiry_debt.
    now rewrite (core_transition_keeps_ledger keq S program before after label Accepted), Outcomes.
  Qed.

  Lemma expiry_spends_debt before child after :
    Reachable before -> Step before (Expire child) = Some after ->
    expiry_debt after < expiry_debt before.
  Proof.
    intros Reached Accepted.
    pose proof (invocation_reachable_step keq S program before (Expire child) after Reached Accepted)
      as NextReached.
    destruct (reachable_outcomes_are_distinct_admitted_scopes keq S program after NextReached)
      as [Distinct Subset].
    pose proof (@NoDup_incl_length nat _ _ Distinct Subset) as Bounded.
    rewrite length_map in Bounded.
    pose proof (step_records_only_its_terminal_child keq S program before (Expire child) after Accepted)
      as Outcome. cbn [terminal_child] in Outcome.
    destruct Outcome as (_ & _ & Outcome).
    pose proof (Permutation_length Outcome) as Count. cbn [length] in Count.
    cbn [invocation_step] in Accepted.
    destruct (blocks_retirement S before child); [|discriminate].
    pose proof (settle_scope_keeps_ledger keq S program before after child ForcedExpired Accepted)
      as SameAdmissions.
    unfold expiry_debt. rewrite SameAdmissions in Bounded |- *. lia.
  Qed.

  Theorem expiry_enabled_iff before child :
    (exists after, Step before (Expire child) = Some after) <->
    blocks_retirement S before child = true /\
    pending_scope S before child = true /\
    logged S before child = false.
  Proof.
    cbn [invocation_step]. unfold settle_scope.
    destruct (blocks_retirement S before child);
    destruct (pending_scope S before child) eqn:Pending;
    destruct (logged S before child);
      cbn [andb negb]; try (split; [intros (? & Impossible); discriminate|intuition discriminate]).
    split; [intros _; auto|]. intros _.
    unfold pending_scope in Pending.
    destruct (fibers S (underlying S before) child) as [f|] eqn:Child; [|discriminate].
    unfold core_transition. cbn [istep Calculus.step]. rewrite Child.
    now eexists.
  Qed.

  Section Progress.
    Context (ceq : forall a b : C, {a = b} + {a <> b}).
    Context (budget : nat).
    Hypothesis bounded : forall c, Bounded S budget (ibody S (program c)).

    Lemma reachable_has_intersect_invariant s :
      Reachable s -> IInv keq S program budget (underlying S s).
    Proof.
      intros [history Prefix].
      destruct (invocation_run_projects keq S program (initial S) history s Prefix)
        as [native Native].
      apply (iinv_reachable keq S ceq program budget bounded).
      now exists native.
    Qed.

    Theorem quiet_has_no_retirement_blocking_unsettled_scope before owner child :
      Reachable before -> scheduler_quiet before ->
      In (owner, child) (admitted S before) -> ~ In child (outcome_ids S before) ->
      blocks_retirement S before child = false.
    Proof.
      intros Reached Quiet Admitted Unlogged.
      destruct (blocks_retirement S before child) eqn:Blocks; [|reflexivity].
      exfalso.
      assert (NotRecorded : logged S before child = false).
      { destruct (logged S before child) eqn:Recorded; [|reflexivity].
        apply logged_in_outcomes in Recorded. contradiction. }
      destruct (reachable_unlogged_scope_is_physically_pinned keq S program ceq budget bounded
        before Reached owner child Admitted Unlogged)
        as (view & f & Located & Parent & Pending & Installed & Capture).
      destruct (proj2 (expiry_enabled_iff before child)
        (conj Blocks (conj (marked_pending S before owner child f Admitted Located Pending) NotRecorded)))
        as [after Expired].
      apply (Quiet after). right. now exists child.
    Qed.

    Context (rank : C -> nat) (bound : nat).
    Hypothesis ranked : forall c c', IAbove S program c c' -> rank c < rank c'.
    Hypothesis rank_bounded : forall c, rank c <= bound.

    Theorem lifecycle_and_expiry_terminate before :
      Reachable before -> Acc scheduler_step before.
    Proof.
      assert (ByDebt : forall debt before,
        expiry_debt before = debt -> Reachable before -> Acc scheduler_step before).
      { induction debt as [debt Smaller] using lt_wf_ind.
        intros current Count Reached.
        assert (CoreAcc : Acc (InvocationLifecycle keq S program budget) current).
        { destruct Reached as [history Prefix].
          exact (invocation_lifecycle_terminates keq S program ceq budget rank bound
            bounded ranked rank_bounded history current Prefix). }
        revert Count Reached.
        induction CoreAcc as [current_state _ CoreSmaller]. intros Count Reached.
        constructor. intros after [(n & label & Lifecycle & Move)|(child & Expired)].
        - apply CoreSmaller.
          + split; [now apply reachable_has_intersect_invariant|].
            now exists n, label.
          + now rewrite (core_keeps_expiry_debt current_state label after Move).
          + exact (invocation_reachable_step keq S program current_state (Core label) after Reached Move).
        - apply (Smaller (expiry_debt after)).
          + rewrite <- Count. eapply expiry_spends_debt; eassumption.
          + reflexivity.
          + exact (invocation_reachable_step keq S program current_state (Expire child) after Reached Expired). }
      exact (ByDebt (expiry_debt before) before eq_refl).
    Qed.
  End Progress.
End Scheduler.

Print Assumptions expiry_spends_debt.
Print Assumptions expiry_enabled_iff.
Print Assumptions quiet_has_no_retirement_blocking_unsettled_scope.
Print Assumptions lifecycle_and_expiry_terminate.
