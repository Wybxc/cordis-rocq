(** A scope leaves the pending ledger through one explicit terminal outcome.
    The terminal receipt and the later physical removal are separate steps. *)

From Stdlib Require Import List Bool PeanoNat Permutation Lia.
From Cordis Require Import Service Calculus Preservation Termination.
From Cordis Require Import Ext.Intersect Ext.IntersectLive Ext.InvocationIntersect Ext.InvocationHolds.
Import ListNotations.

Section Outcomes.
  Context {K : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) {C E : Type} (program : C -> @IComponent K S C E).

  Local Notation InvokeState := (@InvocationState K S C).
  Local Notation Label := (@InvocationLabel C E).
  Local Notation Step := (invocation_step keq S program).
  Local Notation Run := (invocation_run keq S program).

  Definition terminal_child (label : Label) : option nat :=
    match label with Confirm scope | Expire scope => Some scope | _ => None end.

  Lemma logged_in_outcomes (s : InvokeState) child :
    logged S s child = true <-> In child (outcome_ids S s).
  Proof.
    unfold logged. rewrite existsb_exists. split.
    - intros [id [Here Same]]. now apply Nat.eqb_eq in Same as ->.
    - intro Here. exists child. now rewrite Nat.eqb_refl.
  Qed.

  Lemma settle_records_one_fresh_outcome s child cause after :
    settle_scope keq S program s child cause = Some after ->
    In child (map snd (admitted S s)) /\ ~ In child (outcome_ids S s) /\
      Permutation (outcome_ids S after) (child :: outcome_ids S s).
  Proof.
    unfold settle_scope. destruct (pending_scope S s child && negb (logged S s child))
      eqn:Can; [|discriminate].
    apply andb_true_iff in Can as [Pending Fresh].
    apply negb_true_iff in Fresh. intro Accepted.
    split.
    - unfold pending_scope in Pending.
      destruct (fibers S (underlying S s) child); [|discriminate].
      apply andb_true_iff in Pending as [_ Found]. apply existsb_exists in Found.
      destruct Found as ([owner id] & Here & Same). cbn in Same. apply Nat.eqb_eq in Same as ->.
      exact (in_map snd _ _ Here).
    - split; [intro Contains; apply logged_in_outcomes in Contains; congruence|].
      unfold core_transition in Accepted.
      destruct (istep keq S program (underlying S s) (ICore (ODispose child)));
        cbn in Accepted; [|discriminate].
      injection Accepted as <-. destruct cause; cbn [record_outcome outcome_ids confirmed expired].
      + reflexivity.
      + apply Permutation_sym, Permutation_middle.
  Qed.

  Lemma step_records_only_its_terminal_child s label after :
    Step s label = Some after ->
    match terminal_child label with
    | None => outcome_ids S after = outcome_ids S s
    | Some child =>
        In child (map snd (admitted S s)) /\ ~ In child (outcome_ids S s) /\
          Permutation (outcome_ids S after) (child :: outcome_ids S s)
    end.
  Proof.
    destruct label as [l|actor handler event|child|child]; cbn [invocation_step terminal_child].
    - destruct (core_allowed S s l); [|discriminate].
      unfold core_transition. destruct (istep keq S program (underlying S s) (ICore l));
        cbn; [intros [= <-]; reflexivity|discriminate].
    - intro H.
      destruct (admit_scope_checks_open_endpoints keq S program _ _ _ _ _ H)
        as (? & _ & _ & ->). reflexivity.
    - apply settle_records_one_fresh_outcome.
    - destruct (blocks_retirement S s child); [apply settle_records_one_fresh_outcome|discriminate].
  Qed.

  Lemma outcomes_persist s label after child :
    Step s label = Some after -> In child (outcome_ids S s) -> In child (outcome_ids S after).
  Proof.
    intros StepAccepted Existing.
    pose proof (step_records_only_its_terminal_child _ _ _ StepAccepted) as Record.
    destruct (terminal_child label) as [scope|].
    - destruct Record as (_ & _ & Perm). apply (Permutation_in child (Permutation_sym Perm)).
      now right.
    - now rewrite Record.
  Qed.

  Lemma observed_terminal_step_names_its_child s label after child :
    Step s label = Some after -> terminal_child label = Some child -> In child (outcome_ids S after).
  Proof.
    intros Accepted Written.
    pose proof (step_records_only_its_terminal_child _ _ _ Accepted) as Record.
    rewrite Written in Record. destruct Record as (_ & _ & Perm).
    apply (Permutation_in child (Permutation_sym Perm)). now left.
  Qed.

  Definition outcome_ledger (s : InvokeState) : Prop :=
    NoDup (outcome_ids S s) /\ incl (outcome_ids S s) (map snd (admitted S s)).

  Lemma step_preserves_outcome_ledger s label after :
    Step s label = Some after -> outcome_ledger s -> outcome_ledger after.
  Proof.
    intros Accepted [NoDuplicates Subset].
    assert (Admissions : incl (map snd (admitted S s)) (map snd (admitted S after))).
    { intros child Here. apply in_map_iff in Here as ([owner id] & <- & Here).
      apply in_map. eapply step_keeps_admission; eassumption. }
    pose proof (step_records_only_its_terminal_child _ _ _ Accepted) as Record.
    unfold outcome_ledger. destruct (terminal_child label) as [child|].
    - destruct Record as (Admitted & Fresh & Perm). split.
      + apply (Permutation_NoDup (Permutation_sym Perm)). now constructor.
      + intros id Here. apply Admissions. apply (Permutation_in id Perm) in Here.
        destruct Here as [<-|Here]; [exact Admitted|now apply Subset].
    - rewrite Record. split; [exact NoDuplicates|]. intros child Here. now apply Admissions, Subset.
  Qed.

  Lemma run_preserves_outcome_ledger s labels after :
    Run s labels = Some after -> outcome_ledger s -> outcome_ledger after.
  Proof.
    revert s. induction labels as [|label tail IH]; intros s Accepted Invariant.
    - cbn in Accepted. now injection Accepted as <-.
    - cbn [invocation_run] in Accepted. destruct (Step s label) as [mid|] eqn:Transition;
        [|discriminate].
      apply (IH mid Accepted). eapply step_preserves_outcome_ledger; eassumption.
  Qed.

  Definition invocation_reachable (s : InvokeState) : Prop :=
    exists labels, Run (@initial K S C) labels = Some s.

  Theorem reachable_outcomes_are_distinct_admitted_scopes s :
    invocation_reachable s -> outcome_ledger s.
  Proof.
    intros [labels Accepted]. apply (run_preserves_outcome_ledger _ _ _ Accepted).
    change (NoDup (@nil nat) /\ incl (@nil nat) []).
    split; [apply NoDup_nil|intros id Absent; contradiction].
  Qed.

  Lemma invocation_run_append s prefix suffix :
    Run s (prefix ++ suffix) = match Run s prefix with Some mid => Run mid suffix | None => None end.
  Proof.
    revert s. induction prefix as [|label rest IH]; intro s; [reflexivity|].
    cbn [app invocation_run]. destruct (Step s label); [apply IH|reflexivity].
  Qed.

  Lemma invocation_reachable_step s label after :
    invocation_reachable s -> Step s label = Some after -> invocation_reachable after.
  Proof.
    intros [labels Accepted] Transition. exists (labels ++ [label]).
    rewrite invocation_run_append, Accepted. cbn [invocation_run]. now rewrite Transition.
  Qed.

  Lemma step_admissions_are_old_or_new s label after :
    Step s label = Some after -> forall owner child, In (owner, child) (admitted S after) ->
    In (owner, child) (admitted S s) \/
      exists handler event, label = Admit owner handler event /\ child = next S (underlying S s).
  Proof.
    destruct label as [l|actor handler event|scope|scope]; cbn [invocation_step]; intros H owner child Here.
    - left. destruct (core_allowed S s l); [|discriminate].
      now rewrite (core_transition_keeps_ledger keq S program s after l H) in Here.
    - destruct (admit_scope_checks_open_endpoints keq S program _ _ _ _ _ H)
        as (? & _ & _ & ->).
      destruct Here as [[= <- <-]|Here]; [right; now exists handler, event|now left].
    - left. now rewrite (settle_scope_keeps_ledger keq S program s after scope HostConfirmed H) in Here.
    - destruct (blocks_retirement S s scope); [|discriminate].
      left. now rewrite (settle_scope_keeps_ledger keq S program s after scope ForcedExpired H) in Here.
  Qed.

  Section Physical.
    Context (ceq : forall a b : C, {a = b} + {a <> b}) (budget : nat).
    Hypothesis bounded : forall c, Bounded S budget (ibody S (program c)).

    Definition unlogged_pins (s : InvokeState) : Prop :=
      forall owner child, In (owner, child) (admitted S s) -> ~ In child (outcome_ids S s) ->
      exists view, pinned S (underlying S s) owner child view.

    Lemma step_preserves_unlogged_pins s label after :
      IReachable keq S program (underlying S s) -> unlogged_pins s ->
      Step s label = Some after -> unlogged_pins after.
    Proof.
      intros Reach Pins Accepted owner child Here Unlogged.
      pose proof (iinv_reachable keq S ceq program budget bounded (underlying S s) Reach) as I.
      pose proof (ii_wf keq S program budget _ I) as W.
      destruct (step_admissions_are_old_or_new _ _ _ Accepted owner child Here)
        as [Existing|(handler & event & -> & ->)].
      - assert (UnloggedBefore : ~ In child (outcome_ids S s)).
        { intro Already. apply Unlogged. eapply outcomes_persist; eassumption. }
        destruct (Pins _ _ Existing UnloggedBefore) as (view & Pin).
        exists view. eapply unsettled_step_preserves_pin; try eassumption.
        + exact (ii_so keq S program budget _ I).
        + intro IsTerminal. subst label. apply Unlogged.
          eapply observed_terminal_step_names_its_child; [exact Accepted|reflexivity].
        + intro IsTerminal. subst label. apply Unlogged.
          eapply observed_terminal_step_names_its_child; [exact Accepted|reflexivity].
      - exact (proj2 (recorded_admission_opens_physical_pin keq S program s after owner handler event W Accepted)).
    Qed.

    Lemma run_preserves_unlogged_pins s labels after :
      IReachable keq S program (underlying S s) -> unlogged_pins s ->
      Run s labels = Some after -> unlogged_pins after.
    Proof.
      revert s. induction labels as [|label tail IH]; intros s Reach Pins Accepted.
      - cbn in Accepted. now injection Accepted as <-.
      - cbn [invocation_run] in Accepted. destruct (Step s label) as [mid|] eqn:Transition;
          [|discriminate].
        apply (IH mid); [| |exact Accepted].
        + eapply step_preserves_underlying_reachability; eassumption.
        + eapply step_preserves_unlogged_pins; eassumption.
    Qed.

    Theorem reachable_unlogged_scope_is_physically_pinned s :
      invocation_reachable s -> unlogged_pins s.
    Proof.
      intros [labels Accepted]. eapply run_preserves_unlogged_pins; [| |exact Accepted].
      - now exists [].
      - intros ? ? Impossible. contradiction.
    Qed.

    Theorem unloaded_admitted_scope_has_exactly_one_outcome s owner child :
      invocation_reachable s -> In (owner, child) (admitted S s) ->
      fibers S (underlying S s) child = None ->
      count_occ Nat.eq_dec (outcome_ids S s) child = 1.
    Proof.
      intros Reach Admitted Absent.
      pose proof (reachable_outcomes_are_distinct_admitted_scopes _ Reach) as [NoDuplicates _].
      apply (proj1 (NoDup_count_occ' Nat.eq_dec _) NoDuplicates).
      destruct (in_dec Nat.eq_dec child (outcome_ids S s)) as [Present|Missing]; [exact Present|].
      exfalso.
      destruct (reachable_unlogged_scope_is_physically_pinned _ Reach _ _ Admitted Missing)
        as (view & fiber & Found & _).
      congruence.
    Qed.
  End Physical.
End Outcomes.

Print Assumptions reachable_outcomes_are_distinct_admitted_scopes.
Print Assumptions reachable_unlogged_scope_is_physically_pinned.
Print Assumptions unloaded_admitted_scope_has_exactly_one_outcome.
