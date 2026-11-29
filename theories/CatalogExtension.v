(** * Conservative extension of the component catalog

    The calculus reads a fixed total table during replay. A larger catalog
    may fill in rows outside a closed slice of that table. If the word
    inserts only components from the slice, both catalogs yield exactly
    the same result, including refusal of a word.

    Closure follows all startup spawns, including those in operation
    continuations, and all reaction targets. This theorem concerns adding
    declarations, before any component outside the slice is inserted. *)

From Stdlib Require Import List Bool.
From Cordis Require Import Service Calculus Progress.
Import ListNotations.

Section CatalogExtension.
  Context {K C : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Sigma : Service) (before after : C -> @Component K Sigma C).
  Context (old : C -> Prop).
  Hypothesis same_row : forall c, old c -> before c = after c.
  Hypothesis closed_row : forall c d, old c -> Spawns Sigma before c d -> old d.

  Local Notation State := (@State K Sigma C).
  Local Notation Fiber := (@Fiber K Sigma C).
  Local Notation Life := (@Life K Sigma C).
  Local Notation Prog := (@Prog K Sigma C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Sigma).
  Local Notation comp := (comp Sigma).
  Local Notation life := (life Sigma).

  Definition catalog_program (p : Prog) : Prop :=
    forall c, SpawnIn Sigma c p -> old c.

  Definition catalog_life (l : Life) : Prop :=
    match l with
    | Loading _ p _ _ => catalog_program p
    | _ => True
    end.

  Definition catalog_fiber (f : Fiber) : Prop :=
    old (comp f) /\ catalog_life (life f).

  Definition catalog_state (s : State) : Prop :=
    forall n f, fibers s n = Some f -> catalog_fiber f.

  Definition catalog_label (l : Label) : Prop :=
    match l with OInsert c => old c | _ => True end.

  Lemma catalog_state_init : catalog_state (@init K Sigma C).
  Proof. intros n f H; discriminate. Qed.

  Lemma catalog_target s n :
    catalog_state s -> target Sigma before s n = target Sigma after s n.
  Proof.
    intro Hs. unfold target. destruct (fibers s n) as [f|] eqn:Hf; [|reflexivity].
    rewrite (same_row _ (proj1 (Hs _ _ Hf))). reflexivity.
  Qed.

  Lemma catalog_conflict s c :
    catalog_state s -> old c ->
    conflict K_eq_dec Sigma before s c = conflict K_eq_dec Sigma after s c.
  Proof.
    intros Hs Hc. unfold conflict. rewrite (same_row _ Hc).
    induction (names Sigma s) as [|n ns IH]; cbn [existsb].
    - reflexivity.
    - rewrite IH. destruct (fibers s n) as [f|] eqn:Hf; [|reflexivity].
      rewrite (same_row _ (proj1 (Hs _ _ Hf))). reflexivity.
  Qed.

  Lemma catalog_load s n f p acc w :
    catalog_state s -> old (comp f) -> catalog_program p ->
    load_step K_eq_dec Sigma before s n f p acc w =
    load_step K_eq_dec Sigma after s n f p acc w.
  Proof.
    intros Hs Hf Hp. destruct p; cbn [load_step].
    all: try (rewrite (same_row _ Hf); reflexivity).
    all: try reflexivity.
    rewrite (catalog_conflict s _ Hs) by (apply Hp; constructor).
    reflexivity.
  Qed.

  (** No assumption on service operations is needed for replay transport. *)
  Theorem catalog_step s l :
    catalog_state s -> catalog_label l ->
    step K_eq_dec Sigma before s l = step K_eq_dec Sigma after s l.
  Proof.
    intros Hs Hl. destruct l as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [step] in *.
    - rewrite (catalog_conflict s c Hs Hl). reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite (catalog_target s n Hs).
      destruct (fibers s n) as [f|] eqn:Hf; [|reflexivity].
      rewrite (same_row _ (proj1 (Hs _ _ Hf))). reflexivity.
    - destruct (fibers s n) as [f|] eqn:Hf; [|reflexivity].
      destruct (life f) as [|p acc w| |] eqn:Life; try reflexivity.
      destruct (Hs _ _ Hf) as [Hc Hp]. rewrite Life in Hp.
      unfold may_step, target_is. rewrite (catalog_target s n Hs).
      rewrite (catalog_load s n f p acc w Hs Hc Hp). reflexivity.
    - unfold target_is. rewrite (catalog_target s n Hs). reflexivity.
    - unfold target_is. rewrite (catalog_target s n Hs). reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - destruct (fibers s n) as [f|] eqn:Hf; [|reflexivity].
      destruct (life f) as [| |acc w|]; try reflexivity.
      pose proof (proj1 (Hs _ _ Hf)) as Hc.
      rewrite <- (same_row _ Hc).
      destruct (nth_error (reacts Sigma (before (comp f))) i) as [d|] eqn:Hd; [|reflexivity].
      rewrite (catalog_conflict s d Hs); [reflexivity |].
      eapply closed_row; [exact Hc | right; eapply nth_error_In; exact Hd].
    - reflexivity.
  Qed.

  Lemma catalog_update s n ofib :
    catalog_state s ->
    (forall f, ofib = Some f -> catalog_fiber f) ->
    catalog_state (with_fibers Sigma s (fupd Sigma (fibers s) n ofib)).
  Proof.
    intros Hs Ho m f Hf. cbn [with_fibers fibers] in Hf. unfold fupd in Hf.
    destruct (Nat.eqb m n); [now apply Ho | now apply (Hs m)].
  Qed.

  Lemma catalog_set_fiber s n f :
    catalog_state s -> catalog_fiber f -> catalog_state (set_fiber Sigma s n f).
  Proof. intros Hs Hf. apply catalog_update; [exact Hs|]. now intros ? [= <-]. Qed.

  Lemma catalog_set_life s n f l :
    catalog_state s -> old (comp f) -> catalog_life l ->
    catalog_state (set_life Sigma s n f l).
  Proof. intros Hs Hf Hl. apply catalog_set_fiber; [exact Hs|]. now split. Qed.

  Lemma catalog_undo s s' n f u acc w err :
    catalog_state s -> old (comp f) ->
    undo_step K_eq_dec Sigma s n f u acc w err = Some s' -> catalog_state s'.
  Proof.
    intros Hs Hc Hu. destruct u; cbn [undo_step] in Hu.
    all: repeat match type of Hu with
      | context [match ?r with _ => _ end] => destruct r
      end; try discriminate.
    all: injection Hu as <-; apply catalog_set_life; [exact Hs | exact Hc | exact I].
  Qed.

  Lemma catalog_load_preserved s n f p acc w :
    catalog_state s -> old (comp f) -> catalog_program p ->
    catalog_state (load_step K_eq_dec Sigma before s n f p acc w).
  Proof.
    intros Hs Hc Hp. destruct p as [| |k a next|k st p|d p]; cbn [load_step].
    - now apply catalog_set_life.
    - now apply catalog_set_life.
    - destruct (if kmem K_eq_dec k (deps Sigma (before (comp f))) then lookup_view K_eq_dec k w
                else match binds Sigma s k with
                     | Some b => if Nat.eqb (owner Sigma b) n then Some (pid Sigma b) else None
                     | None => None
                     end) as [r|].
      2: now apply catalog_set_life.
      destruct (binds Sigma s k) as [b|]; [|now apply catalog_set_life].
      destruct (Nat.eqb (pid Sigma b) r); [|now apply catalog_set_life].
      destruct (run a (Calculus.next Sigma s) (bst Sigma b)) as [[[value undo] result]|].
      + apply catalog_set_life; [exact Hs|exact Hc|].
        intros c H. apply Hp. eapply spi_op. exact H.
      + now apply catalog_set_life.
    - destruct (kmem K_eq_dec k (provs Sigma (before (comp f)))); [|now apply catalog_set_life].
      destruct (binds Sigma s k); [now apply catalog_set_life|].
      apply catalog_set_life; [exact Hs|exact Hc|].
      intros c H. apply Hp. now apply spi_prov.
    - destruct (conflict K_eq_dec Sigma before s d); [now apply catalog_set_life|].
      apply catalog_set_life.
      + apply catalog_update; [exact Hs|]. intros ? [= <-].
        split; [apply Hp; constructor|exact I].
      + exact Hc.
      + intros c H. apply Hp. now apply spi_spawn.
  Qed.

  Lemma catalog_step_preserved s s' l :
    catalog_state s -> catalog_label l ->
    step K_eq_dec Sigma before s l = Some s' ->
    catalog_state s'.
  Proof.
    intros Hs Hl Hstep.
    destruct l as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [step] in Hstep.
    all: try (destruct (fibers s n) as [f|] eqn:Hf; [|discriminate];
              pose proof (Hs _ _ Hf) as [Hc Hp]).
    - destruct (conflict K_eq_dec Sigma before s c); [discriminate|].
      injection Hstep as <-. apply catalog_update; [exact Hs|].
      intros ? [= <-]. now split.
    - injection Hstep as <-. apply catalog_set_fiber; [exact Hs|]. now split.
    - destruct (life f) as [[err|]| | |]; try discriminate.
      injection Hstep as <-. now apply catalog_set_life.
    - destruct (life f) as [[err|]| | |]; try discriminate.
      destruct (target Sigma before s n) as [w|]; [|discriminate].
      injection Hstep as <-. apply catalog_set_life; [exact Hs|exact Hc|].
      intros c H. eapply closed_row; [exact Hc|]. now left.
    - destruct (life f) as [|p acc w| |] eqn:Life; try discriminate.
      destruct (may_step K_eq_dec Sigma before s n p w); [|discriminate].
      injection Hstep as <-. apply catalog_load_preserved; [exact Hs|exact Hc|].
      exact Hp.
    - destruct (life f) as [|p acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Sigma before s n w); [discriminate|].
      injection Hstep as <-. now apply catalog_set_life.
    - destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Sigma before s n w); [discriminate|].
      injection Hstep as <-. now apply catalog_set_life.
    - destruct (life f) as [| | |[|u acc] w err]; try discriminate.
      destruct (held Sigma s n (u :: acc)); [discriminate|].
      exact (catalog_undo s s' n f u acc w err Hs Hc Hstep).
    - destruct (life f) as [| | |[|[| |child] acc] w err]; try discriminate.
      destruct (fibers s child) as [g|] eqn:Hg; [|discriminate].
      destruct (held Sigma s n (USpawn Sigma child :: acc) || disposed Sigma g); [discriminate|].
      injection Hstep as <-. apply catalog_set_fiber; [exact Hs|].
      exact (Hs _ _ Hg).
    - destruct (life f) as [| | |[|u acc] w err]; try discriminate.
      injection Hstep as <-. now apply catalog_set_life.
    - destruct (life f) as [err| | |]; try discriminate.
      destruct (disposed Sigma f && negb (has_child Sigma s n)); [|discriminate].
      injection Hstep as <-. apply catalog_update; [exact Hs|discriminate].
    - destruct (life f) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Sigma (before (comp f))) i) as [d|] eqn:Hd; [|discriminate].
      destruct (disposed Sigma f || conflict K_eq_dec Sigma before s d); [discriminate|].
      injection Hstep as <-. apply catalog_set_life.
      + apply catalog_update; [exact Hs|]. intros ? [= <-]. split; [|exact I].
        eapply closed_row; [exact Hc | right; eapply nth_error_In; exact Hd].
      + exact Hc.
      + exact I.
    - destruct (disposed Sigma f); [discriminate|].
      destruct (life f); try discriminate.
      all: injection Hstep as <-; now apply catalog_set_life.
  Qed.

  (** The same initial or already accepted slice state supports the same
      exact successful endpoints, and rejects the same words. *)
  Theorem catalog_run s labels :
    catalog_state s -> Forall catalog_label labels ->
    run_labels K_eq_dec Sigma before s labels = run_labels K_eq_dec Sigma after s labels.
  Proof.
    intros Hs Hl. revert s Hs. induction Hl as [|l ls Hl Hls IH]; intros s Hs.
    - reflexivity.
    - cbn [run_labels]. rewrite <- (catalog_step s l Hs Hl).
      destruct (step K_eq_dec Sigma before s l) as [s'|] eqn:Hstep; [|reflexivity].
      apply IH. exact (catalog_step_preserved s s' l Hs Hl Hstep).
  Qed.

  Corollary catalog_run_init labels :
    Forall catalog_label labels ->
    run_labels K_eq_dec Sigma before (@init K Sigma C) labels =
    run_labels K_eq_dec Sigma after (@init K Sigma C) labels.
  Proof. intro Hl. exact (catalog_run _ _ catalog_state_init Hl). Qed.

  Lemma catalog_run_append (table : C -> @Component K Sigma C) s prefix suffix :
    run_labels K_eq_dec Sigma table s (prefix ++ suffix) =
    match run_labels K_eq_dec Sigma table s prefix with
    | Some middle => run_labels K_eq_dec Sigma table middle suffix
    | None => None
    end.
  Proof.
    revert s. induction prefix as [|l ls IH]; intro s; cbn [app run_labels].
    - reflexivity.
    - destruct (step K_eq_dec Sigma table s l); [apply IH|reflexivity].
  Qed.

  (** At a declaration-only switch, only the prefix is confined to the old
      slice. The suffix may install or reach newly declared components. *)
  Corollary catalog_switch s prefix suffix :
    catalog_state s -> Forall catalog_label prefix ->
    (match run_labels K_eq_dec Sigma before s prefix with
     | Some middle => run_labels K_eq_dec Sigma after middle suffix
     | None => None
     end) =
    run_labels K_eq_dec Sigma after s (prefix ++ suffix).
  Proof.
    intros Hs Hp. rewrite (catalog_run s prefix Hs Hp), catalog_run_append.
    reflexivity.
  Qed.

  Corollary catalog_quiet s :
    catalog_state s -> (quiet K_eq_dec Sigma before s <-> quiet K_eq_dec Sigma after s).
  Proof.
    intro Hs.
    assert (E : forall n l, In l (@lifecycle_labels C n) ->
                step K_eq_dec Sigma before s l = step K_eq_dec Sigma after s l).
    { intros n l Hl. apply catalog_step; [exact Hs|].
      destruct l; try exact I; cbn in Hl; intuition discriminate. }
    split; intros Hq n l Hl.
    - rewrite <- (E n l Hl). exact (Hq n l Hl).
    - rewrite (E n l Hl). exact (Hq n l Hl).
  Qed.
End CatalogExtension.

Print Assumptions Cordis.CatalogExtension.catalog_step.
Print Assumptions Cordis.CatalogExtension.catalog_run.
Print Assumptions Cordis.CatalogExtension.catalog_run_init.
Print Assumptions Cordis.CatalogExtension.catalog_switch.
Print Assumptions Cordis.CatalogExtension.catalog_quiet.
Print Assumptions Cordis.CatalogExtension.catalog_step_preserved.
