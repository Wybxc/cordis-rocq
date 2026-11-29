(** * Logical revisions of lifecycle observations

    A revision advances at a lifecycle cut when its designated observation
    changes. This records ABA changes without changing any base transition.
    The observer fixes the meaning of equality and the cuts are the states
    reached by the checked labels, not unobserved host actions. *)

From Stdlib Require Import List Arith.PeanoNat Lia.
From Cordis Require Import Service Calculus Progress.
Import ListNotations.

Section RevisionCount.
  Context {O : Type} (eq_dec : forall x y : O, {x = y} + {x <> y}).

  Definition bump (prior current : O) (revision : nat) :=
    if eq_dec prior current then revision else S revision.

  Fixpoint count_changes (prior : O) (samples : list O) : nat :=
    match samples with
    | [] => 0
    | current :: rest => bump prior current (count_changes current rest)
    end.

  Lemma unchanged_iff_all_samples_equal prior samples :
    count_changes prior samples = 0 <-> Forall (eq prior) samples.
  Proof.
    revert prior. induction samples as [|current rest IH]; intros prior.
    - split; [intro; constructor|reflexivity].
    - cbn [count_changes]. unfold bump.
      destruct (eq_dec prior current) as [->|Distinct].
      + rewrite IH. split; [now constructor|intros H; now inversion H].
      + split; [discriminate|intros H; inversion H; contradiction].
  Qed.

  Lemma restored_sample_remembers_both_changes first transient :
    first <> transient -> count_changes first [transient; first] = 2.
  Proof.
    intro Different. cbn [count_changes]. unfold bump.
    destruct (eq_dec first transient), (eq_dec transient first); congruence.
  Qed.
End RevisionCount.

Section CalculusRevisions.
  Context {K C O : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) (table : C -> @Component K Σ C).
  Context (observe : @State K Σ C -> O) (eq_dec : forall x y : O, {x = y} + {x <> y}).
  Local Notation world := (@State K Σ C).

  Fixpoint run_with_revision (s : world) (rev : nat) (word : list (@Label C))
      : option (world * nat) :=
    match word with
    | [] => Some (s, rev)
    | label :: rest =>
        match step K_eq_dec Σ table s label with
        | Some next => run_with_revision next (bump eq_dec (observe s) (observe next) rev) rest
        | None => None
        end
    end.

  Fixpoint observation_history (s : world) (word : list (@Label C)) : option (world * list O) :=
    match word with
    | [] => Some (s, [])
    | label :: rest =>
        match step K_eq_dec Σ table s label with
        | Some next =>
            option_map (fun '(last, samples) => (last, observe next :: samples)) (observation_history next rest)
        | None => None
        end
    end.

  Theorem revisions_erase_to_calc s rev word :
    option_map fst (run_with_revision s rev word) = run_labels K_eq_dec Σ table s word.
  Proof.
    revert s rev. induction word as [|label rest IH]; intros s rev; [reflexivity|].
    cbn [run_with_revision run_labels].
    destruct (step K_eq_dec Σ table s label); [apply IH|reflexivity].
  Qed.

  Theorem revision_counts_exact_observation_history s rev word :
    run_with_revision s rev word =
    option_map (fun '(last, samples) => (last, rev + count_changes eq_dec (observe s) samples))
      (observation_history s word).
  Proof.
    revert s rev. induction word as [|label rest IH]; intros s rev.
    - cbn [run_with_revision observation_history option_map count_changes]. now rewrite Nat.add_0_r.
    - cbn [run_with_revision observation_history].
      destruct (step K_eq_dec Σ table s label) as [next|]; [|reflexivity].
      rewrite IH. destruct (observation_history next rest) as [[last samples]|]; [|reflexivity].
      cbn [option_map count_changes]. unfold bump.
      destruct (eq_dec (observe s) (observe next)); [reflexivity|].
      now rewrite Nat.add_succ_r.
  Qed.

  Theorem unchanged_revision_characterizes_stable_observation s rev word last :
    run_with_revision s rev word = Some (last, rev) <->
    exists samples, observation_history s word = Some (last, samples) /\
      Forall (eq (observe s)) samples.
  Proof.
    rewrite revision_counts_exact_observation_history.
    destruct (observation_history s word) as [[seen samples]|] eqn:History; cbn [option_map].
    - split.
      + intros [= <- Same]. exists samples. split; [reflexivity|].
        apply unchanged_iff_all_samples_equal with (eq_dec := eq_dec). lia.
      + intros (other & [= <- <-] & All).
        apply unchanged_iff_all_samples_equal with (eq_dec := eq_dec) in All.
        rewrite All, Nat.add_0_r. reflexivity.
    - split; [discriminate|intros (? & Impossible & _); discriminate].
  Qed.
End CalculusRevisions.

Print Assumptions restored_sample_remembers_both_changes.
Print Assumptions revisions_erase_to_calc.
Print Assumptions unchanged_revision_characterizes_stable_observation.
