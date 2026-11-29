(** * Exact outcome accounting for journaled resource operations

    Undo consumes the live stack item while retaining the Core journal.
    An accepted resource run records each journaled acquisition exactly
    once when all fibers are uninstalled. The argument uses only the
    Core allocation order and provenance, independently of service laws. *)
From Stdlib Require Import List PeanoNat Bool Lia Permutation Sorted.
From Cordis Require Import Service Calculus Ordering Preservation Recovery.
From CordisErr Require Import Resource CoreLiveTokenFrame.
Import ListNotations.

Section Exactness.
Context {K : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
Context (Sigma : Service) {C : Type} (prog : C -> @Component K Sigma C).
Context (IsAcq : Op Sigma -> bool).
Local Notation State := (@Calculus.State K Sigma C).
Local Notation RState := (@Resource.RState K Sigma C).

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

Lemma popped_live (s : State) n t :
  popped Sigma IsAcq s n = Some t -> Live Sigma s t.
Proof.
  intros Pop. destruct (acquire_head _ _ _ Pop) as (f & k & p & g & acc & w & e & a & At & Stage & _).
  exists n, f, k, p, g. split; [exact At|]. rewrite Stage. now left.
Qed.

Theorem undo_consumes (s after : State) n t :
  Prov Sigma prog s -> sorted_stacks Sigma s ->
  popped Sigma IsAcq s n = Some t ->
  Calculus.step key_eq Sigma prog s (LUndo n) = Some after ->
  ~ Live Sigma after t.
Proof.
  intros Provenance Sorted Pop Accepted.
  destruct (acquire_head _ _ _ Pop) as (f & k & p & g & acc & w & e & a & At & Stage & _).
  cbn [Calculus.step] in Accepted. rewrite At, Stage in Accepted.
  destruct (held Sigma s n (UOp Sigma k p t g :: acc)); [discriminate|].
  apply undo_step_shape in Accepted as (base & -> & Frame).
  intros (m & live & k' & p' & g' & AtLive & Item).
  apply fibers_set_life_inv in AtLive as [[-> ->]|[Other AtLive]].
  - pose proof (Sorted n f At) as Order. rewrite Stage in Order.
    apply StronglySorted_inv in Order as [_ Smaller].
    cbn [life acc_of] in Item.
    rewrite Forall_forall in Smaller. specialize (Smaller t).
    assert (Occurs : In t (op_tokens Sigma acc)).
    { apply in_op_tokens. now exists k', p', g'. }
    exact (Nat.lt_irrefl t (Smaller Occurs)).
  - rewrite Frame in AtLive.
    eapply (pv_tok Sigma prog s Provenance m n live f k' p' g' k p g t);
      [exact Other|exact AtLive|exact At|exact Item|].
    rewrite Stage. now left.
Qed.
End Exactness.

Print Assumptions undo_consumes.

Section OutcomeAccounting.
Context {K : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
Context (Sigma : Service) {C : Type} (prog : C -> @Component K Sigma C).
Context (IsAcq : Op Sigma -> bool).
Local Notation RState := (@Resource.RState K Sigma C).
Local Notation journal := (oplog Sigma).
Local Notation rstep := (Resource.rstep key_eq Sigma prog IsAcq).
Local Notation rrun := (Resource.rrun_labels key_eq Sigma prog IsAcq).

Definition outcomes (s : RState) := released Sigma s ++ leaked Sigma s.

Lemma step_outcomes (s after : RState) label :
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

Theorem ledger_step (s after : RState) label :
  Prov Sigma prog (rcore Sigma s) ->
  sorted_stacks Sigma (rcore Sigma s) ->
  RInv key_eq Sigma prog IsAcq s ->
  exact_ledger s ->
  rstep s label = Some after ->
  exact_ledger after.
Proof.
  intros Provenance Sorted (Well & Older & _) [Unique Past] Accepted.
  pose proof (rstep_core key_eq Sigma prog IsAcq _ _ _ Accepted) as Core.
  pose proof (step_log_clock key_eq Sigma prog _ _ _ Core) as [_ Log].
  assert (OldOutcomes : forall t, In t (outcomes s) ->
    exists a, journal (rcore Sigma after) t = Some a /\ IsAcq a = true /\ ~ Live Sigma (rcore Sigma after) t).
  { intros t Here. destruct (Past t Here) as (a & Entry & Tagged & Gone).
    pose proof (Older t a Entry) as Age.
    exists a. rewrite Log by exact Age. split; [exact Entry|]. split; [exact Tagged|].
    intros Revived. apply Gone.
    eapply step_old_live; eassumption. }
  destruct (step_outcomes _ _ _ Accepted) as [Same|(n & t & Undo & Pop & Recorded)].
  - unfold exact_ledger. now rewrite Same.
  - unfold exact_ledger. split.
    + eapply Permutation_NoDup; [exact Recorded|]. constructor; [|exact Unique].
      intro Duplicate. destruct (Past t Duplicate) as (_ & _ & _ & Gone).
      exact (Gone (popped_live Sigma IsAcq _ _ _ Pop)).
    + intros token Here. apply (Permutation_in token (Permutation_sym Recorded)) in Here.
      destruct Here as [<-|Previous]; [|exact (OldOutcomes _ Previous)].
      destruct (acquire_head Sigma IsAcq _ _ _ Pop) as (_ & _ & _ & _ & _ & _ & _ & a & _ & _ & Entry & Tagged).
      exists a. rewrite Log by exact (Older _ _ Entry). split; [exact Entry|]. split; [exact Tagged|].
      rewrite Undo in Core.
      exact (undo_consumes key_eq Sigma prog IsAcq _ _ _ _ Provenance Sorted Pop Core).
Qed.

Theorem ledger_reachable word (after : RState) :
  rrun (rinit Sigma) word = Some after -> exact_ledger after.
Proof.
  assert (Run : forall labels first (last : RState),
      RInv key_eq Sigma prog IsAcq first ->
      Prov Sigma prog (rcore Sigma first) ->
      sorted_stacks Sigma (rcore Sigma first) ->
      exact_ledger first ->
      rrun first labels = Some last -> exact_ledger last).
  { induction labels as [|label rest IH]; intros first last Resource Provenance Sorted Ledger Accepted;
      cbn [Resource.rrun_labels] in Accepted.
    - now injection Accepted as <-.
    - destruct (rstep first label) as [middle|] eqn:Step; [|discriminate].
      pose proof (rstep_core key_eq Sigma prog IsAcq _ _ _ Step) as Core.
      destruct Resource as (Well & Older & Recorded).
      assert (Before : RInv key_eq Sigma prog IsAcq first) by now split.
      eapply IH; [| | | |exact Accepted].
      + eapply rinv_step; eassumption.
      + eapply prov_step; eassumption.
      + eapply step_sorted_stacks; eassumption.
      + eapply ledger_step; eassumption. }
  intro Accepted. eapply Run; [| | | |exact Accepted].
  - exact (rinv_reachable key_eq Sigma prog IsAcq _ [] eq_refl).
  - apply prov_init.
  - intros n f At. discriminate.
  - split; [constructor|intros _ []].
Qed.

Theorem all_unloaded_exact word (after : RState) :
  rrun (rinit Sigma) word = Some after ->
  (forall n f, fibers Sigma (rcore Sigma after) n = Some f -> is_installed Sigma (life Sigma f) = false) ->
  forall t a, journal (rcore Sigma after) t = Some a -> IsAcq a = true ->
    count_occ Nat.eq_dec (outcomes after) t = 1.
Proof.
  intros Accepted Unloaded t a Journal Tagged.
  pose proof (proj1 (ledger_reachable _ _ Accepted)) as Unique.
  pose proof (proj1 (@NoDup_count_occ nat Nat.eq_dec (outcomes after)) Unique t) as AtMost.
  pose proof (all_unloaded key_eq Sigma prog IsAcq after word Accepted Unloaded t a Journal Tagged) as Reported.
  assert (Present : In t (outcomes after)) by (apply in_or_app; exact Reported).
  pose proof (proj1 (@count_occ_In nat Nat.eq_dec (outcomes after) t) Present) as AtLeast. lia.
Qed.
End OutcomeAccounting.

Print Assumptions ledger_step.
Print Assumptions ledger_reachable.
Print Assumptions all_unloaded_exact.
