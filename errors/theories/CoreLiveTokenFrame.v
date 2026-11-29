(** * Frames for live undo tokens and the Core operation journal

    A Core step cannot introduce an old live undo token. It also preserves
    every journal entry older than the current allocation clock. *)
From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Service Calculus Ordering Preservation.
From CordisErr Require Import Resource.
Import ListNotations.

Section Frames.
Context {K : Type} (key_eq : forall a b : K, {a = b} + {a <> b}).
Context (Sigma : Service) {C : Type} (prog : C -> @Component K Sigma C).
#[local] Abbreviation State := (@Calculus.State K Sigma C).
#[local] Abbreviation Live := (Resource.Live Sigma).

Lemma live_in_fiber (s : State) t n f k p g :
  fibers Sigma s n = Some f ->
  In (UOp Sigma k p t g) (acc_of Sigma (life Sigma f)) ->
  Live s t.
Proof. intros At Item. exists n, f, k, p, g. now split. Qed.

Lemma live_at_kept_base (s base : State) t m f k p g :
  Ordering.keeps Sigma s base ->
  fibers Sigma base m = Some f ->
  In (UOp Sigma k p t g) (acc_of Sigma (life Sigma f)) ->
  Live s t.
Proof.
  intros [Old New] At Item.
  destruct (fibers Sigma s m) as [old|] eqn:Previously.
  - specialize (Old m old Previously). rewrite At in Old. injection Old as ->.
    eapply live_in_fiber; eassumption.
  - destruct (New m f Previously At) as (_ & c & parent & ->). exfalso. exact Item.
Qed.

Lemma live_after_inactive_update (s : State) t id replacement :
  (forall f, replacement = Some f -> acc_of Sigma (life Sigma f) = []) ->
  Live (with_fibers Sigma s (fupd Sigma (fibers Sigma s) id replacement)) t ->
  Live s t.
Proof.
  intros Inactive (m & f & k & p & g & At & Item).
  cbn [with_fibers fibers] in At. unfold fupd in At.
  destruct (Nat.eqb_spec m id) as [->|_].
  - rewrite (Inactive _ At) in Item. exfalso. exact Item.
  - eapply live_in_fiber; eassumption.
Qed.

Lemma live_after_current_life (s base : State) t n f l :
  Ordering.keeps Sigma s base ->
  fibers Sigma s n = Some f ->
  (forall k p g, In (UOp Sigma k p t g) (acc_of Sigma l) ->
    In (UOp Sigma k p t g) (acc_of Sigma (life Sigma f))) ->
  Live (set_life Sigma base n f l) t ->
  Live s t.
Proof.
  intros Frame Found Local (m & old & k & p & g & At & Item).
  destruct (fibers_set_life_inv Sigma base n f l m old At) as [[-> ->]|[_ Other]].
  - cbn [life] in Item. exact (live_in_fiber s t n f k p g Found (Local k p g Item)).
  - eapply live_at_kept_base; eassumption.
Qed.

Lemma live_after_same_life (s : State) t n f disposed' :
  fibers Sigma s n = Some f ->
  Live (set_fiber Sigma s n (mkFiber Sigma (comp Sigma f) (parent Sigma f) disposed' (life Sigma f))) t ->
  Live s t.
Proof.
  intros Found (m & after & k & p & g & At & Item).
  unfold set_fiber, with_fibers, fupd in At. cbn [fibers] in At.
  destruct (Nat.eqb_spec m n) as [->|_].
  - injection At as <-. cbn [life] in Item. eapply live_in_fiber; eassumption.
  - eapply live_in_fiber; eassumption.
Qed.

Lemma loading_actor_keeps_old_token (s : State) n f P acc view t after k p g :
  t < next Sigma s ->
  fibers Sigma (load_step key_eq Sigma prog s n f P acc view) n = Some after ->
  In (UOp Sigma k p t g) (acc_of Sigma (life Sigma after)) ->
  In (UOp Sigma k p t g) acc.
Proof.
  intro Old. unfold load_step. destruct P; cbn zeta.
  all: repeat match goal with |- context [match ?value with _ => _ end] => destruct value end.
  all: intros Found Item; rewrite fibers_set_life, Nat.eqb_refl in Found; injection Found as <-;
    cbn [acc_of life] in Item; try exact Item.
  all: destruct Item as [New|Item]; [|exact Item]; try discriminate.
  all: assert (t = next Sigma s) by congruence; lia.
Qed.

Lemma live_after_loading_is_old (s : State) n f P acc view t :
  WF key_eq Sigma prog s ->
  fibers Sigma s n = Some f ->
  life Sigma f = Loading Sigma P acc view ->
  t < next Sigma s ->
  Live (load_step key_eq Sigma prog s n f P acc view) t ->
  Live s t.
Proof.
  intros Well Found Phase Old (m & after & k & p & g & At & Item).
  destruct (Nat.eq_dec m n) as [->|Other].
  - apply (live_in_fiber s t n f k p g Found). rewrite Phase.
    exact (loading_actor_keeps_old_token _ _ _ _ _ _ _ _ _ _ _ Old At Item).
  - destruct (load_step_shape key_eq Sigma prog s n f P acc view Well Found Phase)
      as (base & l & Shape & Frame & _).
    rewrite Shape in At. apply fibers_set_life_inv in At as [[Equal _]|[_ At]]; [congruence|].
    eapply live_at_kept_base; eassumption.
Qed.

Theorem accepted_core_cannot_resurrect_an_old_token (s after : State) label t :
  WF key_eq Sigma prog s ->
  step key_eq Sigma prog s label = Some after ->
  t < next Sigma s -> Live after t -> Live s t.
Proof.
  intros Well Accepted Older Result.
  destruct label as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in Accepted.
  - destruct (conflict key_eq Sigma prog s c); [discriminate|].
    injection Accepted as <-. eapply live_after_inactive_update; [|exact Result].
    now injection 1 as <-.
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    injection Accepted as <-. eapply live_after_same_life; eassumption.
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [[e|]| | |] eqn:Stage; try discriminate.
    injection Accepted as <-. eapply live_after_current_life;
      [apply keeps_same; reflexivity|exact Found| |exact Result]. intros k p g [].
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [[e|]| | |] eqn:Stage; try discriminate.
    destruct (target Sigma prog s n); [|discriminate].
    injection Accepted as <-. eapply live_after_current_life;
      [apply keeps_same; reflexivity|exact Found| |exact Result]. intros k p g [].
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [|P acc view| |] eqn:Stage; try discriminate.
    destruct (may_step key_eq Sigma prog s n P view); [|discriminate].
    injection Accepted as <-. eapply live_after_loading_is_old; eassumption.
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [|P acc view| |] eqn:Stage; try discriminate.
    destruct (target_is key_eq Sigma prog s n view); [discriminate|].
    injection Accepted as <-. eapply live_after_current_life;
      [apply keeps_same; reflexivity|exact Found| |exact Result]. now rewrite Stage.
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [| |acc view|] eqn:Stage; try discriminate.
    destruct (target_is key_eq Sigma prog s n view); [discriminate|].
    injection Accepted as <-. eapply live_after_current_life;
      [apply keeps_same; reflexivity|exact Found| |exact Result]. now rewrite Stage.
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [| | |[|u rest] view e] eqn:Stage; try discriminate.
    destruct (held Sigma s n (u :: rest)); [discriminate|].
    apply undo_step_shape in Accepted as (base & -> & FiberFrame).
    eapply live_after_current_life; [exact (keeps_same Sigma s base FiberFrame)|exact Found| |exact Result].
    rewrite Stage. intros k p g Item. now right.
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [| | |[|[| | child] rest] view e]; try discriminate.
    destruct (fibers Sigma s child) as [f'|] eqn:Child; [|discriminate].
    destruct (held Sigma s n (USpawn Sigma child :: rest) || disposed Sigma f'); [discriminate|].
    injection Accepted as <-. eapply live_after_same_life; eassumption.
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [| | |[|u rest] view e]; try discriminate.
    injection Accepted as <-. eapply live_after_current_life;
      [apply keeps_same; reflexivity|exact Found| |exact Result]. intros k p g [].
  - destruct (fibers Sigma s n) as [f|]; [|discriminate].
    destruct (life Sigma f); try discriminate.
    destruct (disposed Sigma f && negb (has_child Sigma s n)); [|discriminate].
    injection Accepted as <-. eapply (live_after_inactive_update s t n None); [intros ? H; discriminate H|exact Result].
  - destruct (fibers Sigma s n) as [f|] eqn:Found; [|discriminate].
    destruct (life Sigma f) as [| |acc view|] eqn:Stage; try discriminate.
    destruct (nth_error (reacts Sigma (prog (comp Sigma f))) i) as [c|]; [|discriminate].
    destruct (disposed Sigma f || conflict key_eq Sigma prog s c); [discriminate|].
    injection Accepted as <-.
    eapply live_after_current_life; [|exact Found| |exact Result].
    + split.
      * intros m old Old. cbn [bump with_fibers fibers]. unfold fupd.
        destruct (Nat.eqb_spec m (next Sigma s)) as [->|_]; [|exact Old].
        exfalso. pose proof (wf_names key_eq Sigma prog s Well _ _ Old). lia.
      * intros m new Missing At. cbn [bump with_fibers fibers] in At. unfold fupd in At.
        destruct (Nat.eqb_spec m (next Sigma s)) as [->|_]; [|congruence].
        injection At as <-. split; [reflexivity|]. now exists c, n.
    + rewrite Stage. intros k p g [Spawn|Item]; [discriminate|exact Item].
  - fold (step key_eq Sigma prog s (ORestart n)) in Accepted.
    apply restart_shape in Accepted as (f & acc & view & Found & _ & [P Stage] & ->).
    eapply live_after_current_life;
      [apply keeps_same; reflexivity|exact Found| |exact Result].
    now destruct Stage as [Stage|Stage]; rewrite Stage.
Qed.

(** The original operation stays in the ghost log and a step does not
    move the fresh-token watermark backward. *)
Theorem core_preserves_old_oplog_and_clock (s after : State) label :
  step key_eq Sigma prog s label = Some after ->
  next Sigma s <= next Sigma after /\
  forall t, t < next Sigma s -> oplog Sigma after t = oplog Sigma s t.
Proof.
  intro Accepted.
  destruct label; cbn [Calculus.step] in Accepted.
  all: repeat match type of Accepted with
       | context [match ?value with _ => _ end] => destruct value
       end; try discriminate.
  all: try (unfold undo_step in Accepted;
    repeat match type of Accepted with
    | context [match ?value with _ => _ end] => destruct value
    end; try discriminate).
  all: injection Accepted as <-.
  all: try solve [split; [cbn; lia|intros; reflexivity]].
  all: unfold load_step; match goal with
       | |- context [match ?program with PDone => _ | _ => _ end] => destruct program
       end; cbn zeta.
  all: repeat match goal with |- context [match ?value with _ => _ end] => destruct value end.
  all: split; [cbn; lia|intros t Old; cbn; try reflexivity].
  all: rewrite (proj2 (Nat.eqb_neq t (next Sigma s)) ltac:(lia)); reflexivity.
Qed.

End Frames.

Print Assumptions accepted_core_cannot_resurrect_an_old_token.
Print Assumptions core_preserves_old_oplog_and_clock.
