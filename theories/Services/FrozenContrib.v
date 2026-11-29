(** * Frozen data and a bag of contributions

    A provider supplies the frozen data. During activation, a component may
    read those data or add an entry to the bag. An inverse removes one
    occurrence of the entry, so equal entries retain their multiplicity and
    their insertion order is irrelevant.

    The read is independent of the bag. Host observations may inspect the
    whole bag, provided they respect permutation. The proofs reuse the
    listener model's removal operation and its permutation lemmas. *)

From Stdlib Require Import List Permutation RelationClasses.
From Cordis Require Import Prelude Service ServiceSeq Compose Listeners.
Import ListNotations.

Section FrozenContrib.
  Context (F C : Type).
  Context (c_eq_dec : forall x y : C, {x = y} + {x <> y}).

  Definition frozen_state := (F * list C)%type.
  Definition frozen_eq (s s' : frozen_state) : Prop :=
    fst s = fst s' /\ Permutation (snd s) (snd s').

  #[local] Instance frozen_eq_equiv : Equivalence frozen_eq.
  Proof.
    split.
    - intros s; split; reflexivity.
    - intros s s' [Hf Hc]; split; symmetry; assumption.
    - intros s s' s'' [Hf Hc] [Hf' Hc']; split; [congruence|now transitivity (snd s')].
  Qed.

  Inductive FrozenOp := FrozenRead | FrozenPut (c : C).

  Definition frozen_add (c : C) (s : frozen_state) : frozen_state := (fst s, c :: snd s).
  Definition frozen_remove (c : C) (s : frozen_state) : frozen_state :=
    (fst s, remove_first C c_eq_dec c (snd s)).
  Definition frozen_run (a : FrozenOp) (_ : Tok) (s : frozen_state)
      : option (frozen_state * (frozen_state -> frozen_state) * option F) :=
    match a with
    | FrozenRead => Some (s, id, Some (fst s))
    | FrozenPut c => Some (frozen_add c s, frozen_remove c, None)
    end.

  Definition FrozenContrib : Service := {|
    St := frozen_state; st_eq := frozen_eq; st_eq_equiv := frozen_eq_equiv;
    Op := FrozenOp; Out := option F; run := frozen_run
  |}.

  Theorem frozen_initializer_preserved a t s s' g o :
    @run FrozenContrib a t s = Some (s', g, o) ->
    fst s' = fst s /\ forall x, fst (g x) = fst x.
  Proof. destruct a; cbn [run FrozenContrib frozen_run]; intros [= <- <- _]; split; reflexivity. Qed.

  Theorem frozen_read_exact t s :
    @run FrozenContrib FrozenRead t s = Some (s, id, Some (fst s)).
  Proof. reflexivity. Qed.

  Lemma frozen_well_behaved a t : WellBehaved (Σ := FrozenContrib) a t.
  Proof.
    destruct a as [|c]; constructor.
    - intros s s' g o; cbn [run FrozenContrib frozen_run]; intros [= <- <- _]; reflexivity.
    - intros x y [Hf Hc]. cbn [run FrozenContrib frozen_run res_eq].
      split; [now split|]. split; [intro s; reflexivity|now rewrite Hf].
    - intros s s' g o; cbn [run FrozenContrib frozen_run]; intros [= _ <- _].
      intros x y H; exact H.
    - intros s s' g o; cbn [run FrozenContrib frozen_run]; intros [= <- <- _].
      split; [reflexivity|]. cbn [frozen_add frozen_remove snd]. now rewrite rf_head.
    - intros x y [Hf Hc]. cbn [run FrozenContrib frozen_run res_eq].
      split; [split; [exact Hf|cbn [frozen_add snd]; now constructor]|].
      split; [intro s; reflexivity|reflexivity].
    - intros s s' g o; cbn [run FrozenContrib frozen_run]; intros [= _ <- _] x y [Hf Hc].
      split; [exact Hf|cbn [frozen_remove snd]; now apply rf_respects].
  Qed.

  Lemma frozen_inverse_uniform : UniformInv FrozenContrib.
  Proof.
    intros [|c] t s1 s2 s1' s2' g h o1 o2; cbn [run FrozenContrib frozen_run];
      intros [= _ <- _] [= _ <- _] x; reflexivity.
  Qed.

  Lemma frozen_token_irrelevant : TokIrr FrozenContrib.
  Proof. intros [|c] t t' s; cbn [run FrozenContrib frozen_run]; split; reflexivity. Qed.

  Lemma frozen_put_after_in (Good : FrozenOp -> Prop) c t s :
    @After FrozenContrib Good (FrozenPut c) t s -> In c (snd s).
  Proof.
    intros H. induction H as [x x' g o Hr|x a t' x' g o _ IH _ _ Hr].
    - cbn [run FrozenContrib frozen_run] in Hr. injection Hr as <- _ _.
      cbn [frozen_add snd]. now left.
    - destruct a; cbn [run FrozenContrib frozen_run] in Hr; injection Hr as <- _ _;
        [exact IH|cbn [frozen_add snd]; now right].
  Qed.

  Lemma frozen_revert_after : RevAfter FrozenContrib (fun _ _ => True).
  Proof.
    intros [|c] [|d] ta tb g _ _ (s & s' & o & Hg) x Hx;
      cbn [run FrozenContrib frozen_run] in Hg; injection Hg as _ <- _;
      cbn [run FrozenContrib frozen_run shifted_ok].
    - repeat split; reflexivity.
    - repeat split; reflexivity.
    - repeat split; reflexivity.
    - split; [|split; [intro s0; reflexivity|reflexivity]].
      split; [reflexivity|]. cbn [frozen_add frozen_remove snd]. symmetry.
      apply rf_cons_in. exact (frozen_put_after_in _ c ta x Hx).
  Qed.

  Theorem frozen_operations_commute a b ta tb : Commute (Σ := FrozenContrib) a ta b tb.
  Proof.
    intros s. destruct a as [|c], b as [|d]; cbn [seq2 run FrozenContrib frozen_run];
      (split; [|split; reflexivity]).
    - reflexivity.
    - split; reflexivity.
    - split; reflexivity.
    - split; [reflexivity|apply perm_swap].
  Qed.

  Theorem frozen_contrib_hyps : ConfHyps FrozenContrib (fun _ _ => True).
  Proof.
    constructor.
    - exact frozen_well_behaved.
    - exact frozen_inverse_uniform.
    - exact frozen_token_irrelevant.
    - exact frozen_revert_after.
    - intros a b ta tb _ _. apply frozen_operations_commute.
  Qed.

  (** A value-based inverse need not be independent before its own insertion.
      At an empty bag it can instead remove the other writer's contribution. *)
  Theorem equal_puts_not_revert_independent (f : F) c ta tb :
    ~ RevertIndep (Σ := FrozenContrib) (FrozenPut c) ta (FrozenPut c) tb.
  Proof.
    intro H. assert (Hy : yields (Σ := FrozenContrib) (FrozenPut c) ta (frozen_remove c)).
    { exists (f, []), (f, [c]), None. reflexivity. }
    destruct (H _ Hy) as [Shift _].
    specialize (Shift (f, [])).
    cbn [run FrozenContrib frozen_run shifted frozen_remove snd remove_first frozen_add] in Shift.
    destruct Shift as [[_ Bags] _].
    change (Permutation [c] (remove_first C c_eq_dec c [c])) in Bags.
    rewrite rf_head in Bags. apply Permutation_length in Bags. discriminate.
  Qed.

  Section HostObservation.
    Context {R : Type} (view : F -> list C -> R).
    Hypothesis view_bag : forall f xs ys, Permutation xs ys -> view f xs = view f ys.

    Theorem frozen_host_view_respects (s s' : St FrozenContrib) :
      s ≃ s' -> view (fst s) (snd s) = view (fst s') (snd s').
    Proof. intros [Hf Hc]. rewrite Hf. now apply view_bag. Qed.
  End HostObservation.
End FrozenContrib.

Print Assumptions frozen_initializer_preserved.
Print Assumptions frozen_contrib_hyps.
Print Assumptions equal_puts_not_revert_independent.
Print Assumptions frozen_host_view_respects.
