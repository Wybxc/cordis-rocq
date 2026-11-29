(** * Exact outcome accounting for journaled resource operations

    Undo consumes the live stack item while retaining the Core journal.
    An accepted resource run records each journaled acquisition exactly
    once when all fibers are uninstalled, under the Core state-invariant
    premises. *)
From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Service Calculus Ordering Preservation StateInv Recovery Termination Confluence ServiceSeq.
From CordisErr Require Import Resource CoreLiveTokenFrame.
Import ListNotations.

Section Exactness.
Context {K : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
Context (Sigma : Service) {C : Type} (prog : C -> @Component K Sigma C).
Context (IsAcq : Op Sigma -> bool).
#[local] Abbreviation State := (@Calculus.State K Sigma C).
#[local] Abbreviation RState := (@Resource.RState K Sigma C).

Lemma live_is_an_item (s : State) t :
  Live Sigma s t <-> exists k p, StateInv.Item Sigma s k p t.
Proof.
  split.
  - intros (n & f & k & p & g & At & InStack).
    exists k, p, n, f, g. split; [exact At|].
    now apply StateInv.in_uops.
  - intros (k & p & n & f & g & At & InStack).
    exists n, f, k, p, g. split; [exact At|].
    now apply StateInv.in_uops.
Qed.

Lemma acquire_head (s : State) n t :
  popped Sigma IsAcq s n = Some t ->
  exists f k p g acc w e a,
    fibers Sigma s n = Some f /\
    life Sigma f = Unloading Sigma (UOp Sigma k p t g :: acc) w e /\
    oplog Sigma s t = Some a /\ IsAcq a = true.
Proof.
  unfold popped. destruct (fibers Sigma s n) as [f|] eqn:At; [|discriminate].
  destruct (life Sigma f) as [| | |[|[k p old g| |] acc] w e] eqn:Stage; try discriminate.
  destruct (oplog Sigma s old) as [a|] eqn:Op; [|discriminate].
  destruct (IsAcq a) eqn:Tag; [|discriminate]. injection 1 as <-.
  eauto 12.
Qed.

Lemma popped_acquire_has_live_owner (s : State) n t :
  popped Sigma IsAcq s n = Some t -> Live Sigma s t.
Proof.
  intros Pop. destruct (acquire_head _ _ _ Pop) as (f & k & p & g & acc & w & e & a & At & Stage & _).
  exists n, f, k, p, g. split; [exact At|]. rewrite Stage. now left.
Qed.

Theorem one_accepted_undo_consumes_live_acquire Kb (s after : State) n t :
  StateInv.SInv key_eq Sigma prog Kb s ->
  popped Sigma IsAcq s n = Some t ->
  Calculus.step key_eq Sigma prog s (LUndo n) = Some after ->
  ~ Live Sigma after t.
Proof.
  intros Inv Pop Accepted.
  destruct (acquire_head _ _ _ Pop) as (f & k & p & g & acc & w & e & a & At & Stage & _).
  cbn [Calculus.step] in Accepted. rewrite At, Stage in Accepted.
  destruct (held Sigma s n (UOp Sigma k p t g :: acc)); [discriminate|].
  apply undo_step_shape in Accepted as (base & -> & Frame).
  rewrite live_is_an_item. intros (item_key & item_pid & Item).
  pose proof (proj1 (StateInv.item_pop key_eq Sigma prog Kb s base n f k p t g acc w e
    Inv Frame At Stage item_key item_pid t) Item) as [_ Different].
  contradiction.
Qed.
End Exactness.

Print Assumptions one_accepted_undo_consumes_live_acquire.

Section OutcomeAccounting.
Context {K : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
Context (Sigma : Service) {C : Type} (prog : C -> @Component K Sigma C).
Context (IsAcq : Op Sigma -> bool).
#[local] Abbreviation RState := (@Resource.RState K Sigma C).
#[local] Abbreviation journal := (oplog Sigma).
#[local] Abbreviation invariant Kb := (StateInv.SInv key_eq Sigma prog Kb).
#[local] Abbreviation rstep := (Resource.rstep key_eq Sigma prog IsAcq).
#[local] Abbreviation rrun := (Resource.rrun_labels key_eq Sigma prog IsAcq).

Definition outcomes (s : RState) := released Sigma s ++ leaked Sigma s.

Lemma step_outcomes_are_exact (s after : RState) label :
  rstep s label = Some after ->
  outcomes after = outcomes s \/
  exists n t, rlabel label = LUndo n /\
    popped Sigma IsAcq (rcore Sigma s) n = Some t /\
    Permutation (t :: outcomes s) (outcomes after).
Proof.
  destruct label as [label|n].
  - destruct label; cbn [Resource.rstep] in *;
      repeat match goal with |- context [match (step _ _ _ _ _) with _ => _ end] =>
        destruct (step _ _ _ _ _) eqn:Accepted end; try discriminate;
      try solve [injection 1 as <-; now left].
    destruct (popped Sigma IsAcq (rcore Sigma s) n) as [t|] eqn:Tag;
      injection 1 as <-.
    + right. exists n, t. split; [reflexivity|]. split; [exact Tag|reflexivity].
    + now left.
  - cbn [Resource.rstep].
    destruct (popped Sigma IsAcq (rcore Sigma s) n) as [t|] eqn:Tag; [|discriminate].
    destruct (step key_eq Sigma prog (rcore Sigma s) (LUndo n)); [|discriminate].
    injection 1 as <-. right. exists n, t. split; [reflexivity|]. split; [exact Tag|].
    apply Permutation_middle.
Qed.

Definition exact_ledger (s : RState) : Prop :=
  NoDup (outcomes s) /\
  forall t, In t (outcomes s) ->
    exists a, journal (rcore Sigma s) t = Some a /\ IsAcq a = true /\ ~ Live Sigma (rcore Sigma s) t.

Theorem accepted_resource_step_keeps_exact_ledger Kb (s after : RState) label :
  invariant Kb (rcore Sigma s) ->
  RInv key_eq Sigma prog IsAcq s ->
  exact_ledger s ->
  rstep s label = Some after ->
  exact_ledger after.
Proof.
  intros Inv (Well & Older & _) [Unique Past] Accepted.
  pose proof (rstep_core key_eq Sigma prog IsAcq _ _ _ Accepted) as Core.
  pose proof (core_preserves_old_oplog_and_clock key_eq Sigma prog _ _ _ Core) as [_ Log].
  assert (OldOutcomes : forall t, In t (outcomes s) ->
    exists a, journal (rcore Sigma after) t = Some a /\ IsAcq a = true /\ ~ Live Sigma (rcore Sigma after) t).
  { intros t Here. destruct (Past t Here) as (a & Entry & Tagged & Gone).
    pose proof (Older t a Entry) as Age.
    exists a. rewrite Log by exact Age. split; [exact Entry|]. split; [exact Tagged|].
    intros Revived. apply Gone.
    eapply accepted_core_cannot_resurrect_an_old_token; eassumption. }
  destruct (step_outcomes_are_exact _ _ _ Accepted) as [Same|(n & t & Undo & Pop & Recorded)].
  - unfold exact_ledger. now rewrite Same.
  - unfold exact_ledger. split.
    + eapply Permutation_NoDup; [exact Recorded|]. constructor; [|exact Unique].
      intro Duplicate. destruct (Past t Duplicate) as (_ & _ & _ & Gone).
      exact (Gone (popped_acquire_has_live_owner Sigma IsAcq _ _ _ Pop)).
    + intros token Here. apply (Permutation_in token (Permutation_sym Recorded)) in Here.
      destruct Here as [<-|Previous]; [|exact (OldOutcomes _ Previous)].
      destruct (acquire_head Sigma IsAcq _ _ _ Pop) as (_ & _ & _ & _ & _ & _ & _ & a & _ & _ & Entry & Tagged).
      exists a. rewrite Log by exact (Older _ _ Entry). split; [exact Entry|]. split; [exact Tagged|].
      rewrite Undo in Core.
      exact (one_accepted_undo_consumes_live_acquire key_eq Sigma prog IsAcq Kb _ _ _ _ Inv Pop Core).
Qed.

Theorem reachable_resource_ledger_is_exact_if_sinv_stable Kb :
  (forall s after label, invariant Kb s ->
    step key_eq Sigma prog s label = Some after -> invariant Kb after) ->
  forall word (after : RState), rrun (rinit Sigma) word = Some after -> exact_ledger after.
Proof.
  intro Stable.
  assert (Run : forall word first (after : RState),
      invariant Kb (rcore Sigma first) ->
      RInv key_eq Sigma prog IsAcq first ->
      exact_ledger first ->
      rrun first word = Some after -> exact_ledger after).
  { induction word as [|label rest IH]; intros first after Inv Resource Ledger Accepted;
      cbn [Resource.rrun_labels] in Accepted.
    - now injection Accepted as <-.
    - destruct (rstep first label) as [middle|] eqn:Step; [|discriminate].
      eapply IH; [| | |exact Accepted].
      + exact (Stable _ _ _ Inv (rstep_core key_eq Sigma prog IsAcq _ _ _ Step)).
      + eapply rinv_step; eassumption.
      + eapply accepted_resource_step_keeps_exact_ledger; eassumption. }
  intros word after Accepted. eapply Run; [| | |exact Accepted].
  - apply sinv_init.
  - exact (rinv_reachable key_eq Sigma prog IsAcq _ [] eq_refl).
  - split; [constructor|intros _ []].
Qed.

Section CoreServicePremises.
Variable Kb : nat.
Hypothesis BoundedBodies : forall c, Termination.Bounded Sigma Kb (body Sigma (prog c)).
Hypothesis TotalProvision : forall c k, In k (provs Sigma (prog c)) ->
  Confluence.AllDoneProv Sigma k (body Sigma (prog c)).
Hypothesis WellBehavedOps : forall (a : Op Sigma) t, WellBehaved a t.
Hypothesis UniformInverse : forall (a : Op Sigma) t (s1 s2 s1' s2' : St Sigma) g1 g2 o1 o2,
  run a t s1 = Some (s1', g1, o1) ->
  run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2.
Hypothesis RevertIndependence : forall k (a b : Op Sigma) ta tb (g : St Sigma -> St Sigma),
  CoPair Sigma prog k a b -> ta <> tb -> yields a ta g ->
  forall x, After (CoPair Sigma prog k a) a ta x ->
    shifted_ok g (run b tb x) (run b tb (g x)).

Theorem reachable_resource_ledger_is_exact word (after : RState) :
  rrun (rinit Sigma) word = Some after -> exact_ledger after.
Proof.
  apply (reachable_resource_ledger_is_exact_if_sinv_stable Kb).
  exact (sinv_step key_eq Sigma prog Kb BoundedBodies TotalProvision WellBehavedOps
    UniformInverse RevertIndependence).
Qed.

Theorem every_journaled_acquire_has_exactly_one_outcome_when_unloaded word (after : RState) :
  rrun (rinit Sigma) word = Some after ->
  (forall n f, fibers Sigma (rcore Sigma after) n = Some f -> is_installed Sigma (life Sigma f) = false) ->
  forall t a, journal (rcore Sigma after) t = Some a -> IsAcq a = true ->
    count_occ Nat.eq_dec (outcomes after) t = 1.
Proof.
  intros Accepted Unloaded t a Journal Tagged.
  pose proof (proj1 (reachable_resource_ledger_is_exact _ _ Accepted)) as Unique.
  pose proof (proj1 (@NoDup_count_occ nat Nat.eq_dec (outcomes after)) Unique t) as AtMost.
  pose proof (all_unloaded key_eq Sigma prog IsAcq after word Accepted Unloaded t a Journal Tagged) as Reported.
  assert (Present : In t (outcomes after)) by (apply in_or_app; exact Reported).
  pose proof (proj1 (@count_occ_In nat Nat.eq_dec (outcomes after) t) Present) as AtLeast. lia.
Qed.
End CoreServicePremises.
End OutcomeAccounting.

Print Assumptions accepted_resource_step_keeps_exact_ledger.
Print Assumptions reachable_resource_ledger_is_exact.
Print Assumptions every_journaled_acquire_has_exactly_one_outcome_when_unloaded.
