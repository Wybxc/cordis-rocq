(** * Exact contribution ownership refines the logical contribution bag.

    The execution token identifies one live occurrence. It is independent of
    the logical tag used to resolve private names. Erasing only the execution
    token retains tags, names, values, and multiplicities. *)
From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation.
From Cordis Require Import Prelude Service Calculus Recovery Compose Summary
  Listeners Contrib ContribConf.
From Cordis Require EventBus.
Import ListNotations.

Section Tokenized.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).

  Local Notation E := (Entry Tag Name V).
  Local Notation CS := (Contrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation resolve := (resolve Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation rf := (remove_first E (entry_eq_dec Tag Name V tag_eq_dec name_eq_dec v_eq_dec)).
  Definition Owned := (Tok * E)%type.
  Definition OwnedState := list Owned.
  Definition erase_owned (s : OwnedState) : list E := map snd s.
  Definition tokens_unique (s : OwnedState) : Prop := NoDup (map fst s).
  Definition token_live := EventBus.mem E.
  Definition withdraw_token := EventBus.remove_tok E.

  Definition token_run (a : COp Tag Name V) (t : Tok) (s : OwnedState)
      : option (OwnedState * (OwnedState -> OwnedState) * option (Res Tag V)) :=
    match a with
    | Contribute e =>
        if token_live t s then None else Some ((t, e) :: s, withdraw_token t, None)
    | Read q x => Some (s, id, Some (resolve (erase_owned s) q x))
    end.

  Definition TokenContrib : Service := {|
    St := OwnedState; st_eq := @Permutation Owned;
    st_eq_equiv := Permutation_Equivalence Owned;
    Op := COp Tag Name V; Out := option (Res Tag V); run := token_run
  |}.

  Lemma erase_owned_perm s s' :
    Permutation s s' -> Permutation (erase_owned s) (erase_owned s').
  Proof. apply Permutation_map. Qed.

  Lemma token_live_iff t s : token_live t s = true <-> In t (map fst s).
  Proof.
    unfold token_live, EventBus.mem. rewrite existsb_exists, in_map_iff.
    split; intros (entry & First & Second); exists entry; split; try assumption.
    - now apply Nat.eqb_eq in Second.
    - now apply Nat.eqb_eq.
  Qed.

  Lemma token_live_perm t s s' :
    Permutation s s' -> token_live t s = token_live t s'.
  Proof.
    intro P. destruct (token_live t s) eqn:L, (token_live t s') eqn:R; try reflexivity.
    - apply token_live_iff in L. apply (Permutation_in t (Permutation_map fst P)) in L.
      apply token_live_iff in L. congruence.
    - apply token_live_iff in R. apply (Permutation_in t (Permutation_map fst (Permutation_sym P))) in R.
      apply token_live_iff in R. congruence.
  Qed.

  Lemma list_filter_perm {A} (f : A -> bool) (s s' : list A) :
    Permutation s s' -> Permutation (filter f s) (filter f s').
  Proof.
    induction 1 as [|a s s' _ IH|a b s|s s' s'' _ IH _ IH']; cbn.
    - constructor.
    - destruct (f a); [now apply perm_skip|exact IH].
    - destruct (f a), (f b); try reflexivity; apply perm_swap.
    - now transitivity (filter f s').
  Qed.

  Lemma withdraw_token_perm t s s' :
    Permutation s s' -> Permutation (withdraw_token t s) (withdraw_token t s').
  Proof. apply list_filter_perm. Qed.

  Lemma withdraw_token_when_absent t s :
    token_live t s = false -> withdraw_token t s = s.
  Proof. apply EventBus.remove_tok_fresh. Qed.

  Lemma token_live_after_foreign_withdraw t u s :
    t <> u -> token_live u (withdraw_token t s) = token_live u s.
  Proof. apply EventBus.mem_remove_other. Qed.

  Lemma withdraw_token_other t u e s :
    t <> u -> withdraw_token t ((u, e) :: s) = (u, e) :: withdraw_token t s.
  Proof.
    intro Different. unfold withdraw_token, EventBus.remove_tok. cbn [filter fst].
    rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Different)). reflexivity.
  Qed.

  Theorem token_contrib_well_behaved a t : WellBehaved (Σ := TokenContrib) a t.
  Proof.
    constructor.
    - intros s s' undo out Run. destruct a as [e|q x]; cbn [TokenContrib run token_run] in Run.
      + destruct (token_live t s) eqn:Live; [discriminate|].
        injection Run as <- <- _. unfold withdraw_token, EventBus.remove_tok at 1.
        cbn [filter fst]. rewrite Nat.eqb_refl. cbn [negb].
        change (Permutation (withdraw_token t s) s).
        rewrite (withdraw_token_when_absent t s Live). reflexivity.
      + injection Run as <- <- _. reflexivity.
    - intros s s' Perm. change (Permutation s s') in Perm.
      unfold res_eq. cbn [TokenContrib run]. destruct a as [e|q x]; cbn [token_run].
      + rewrite (token_live_perm _ _ _ Perm). destruct (token_live t s'); [exact I|].
        split; [exact (perm_skip (t, e) Perm)|split; [intro x; reflexivity|reflexivity]].
      + split; [exact Perm|split; [intro y; reflexivity|]].
        f_equal. apply resolve_perm, erase_owned_perm, Perm.
    - intros s s' undo out Run left right Perm. destruct a as [e|q x]; cbn [TokenContrib run token_run] in Run.
      + destruct (token_live t s); [discriminate|]. injection Run as _ <- _. now apply withdraw_token_perm.
      + injection Run as _ <- _. exact Perm.
  Qed.

  Lemma token_put_yields e t undo :
    yields (Σ := TokenContrib) (Contribute e) t undo -> undo = withdraw_token t.
  Proof.
    intros (s & s' & out & Run). cbn [TokenContrib run token_run] in Run.
    destruct (token_live t s); [discriminate|]. now injection Run.
  Qed.

  Lemma token_read_yields q x t undo :
    yields (Σ := TokenContrib) (Read q x) t undo -> undo = id.
  Proof. intros (s & s' & out & Run). now injection Run. Qed.

  Theorem token_contrib_revert_indep a b t u :
    contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio a b ->
    t <> u -> RevertIndep (Σ := TokenContrib) a t b u.
  Proof.
    intros Meet Different undo Yields.
    destruct a as [e|q x], b as [e'|q' x']; cbn in Meet; try contradiction.
    - apply token_put_yields in Yields as ->. split.
      + intros s. unfold shifted. cbn [TokenContrib run token_run].
        rewrite (token_live_after_foreign_withdraw t u s Different).
        destruct (token_live u s); [exact I|].
        split; [now rewrite withdraw_token_other|split; [intro x; reflexivity|reflexivity]].
      + intros other s YieldsOther. apply token_put_yields in YieldsOther as ->.
        unfold withdraw_token. now rewrite EventBus.remove_tok_comm.
    - apply token_read_yields in Yields as ->. split.
      + intro s. unfold shifted. cbn [id TokenContrib run token_run]. split; [reflexivity|split; [intro y; reflexivity|reflexivity]].
      + intros. reflexivity.
  Qed.

  Theorem token_contrib_revertible :
    Revertible TokenContrib (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Proof.
    split; [exact token_contrib_well_behaved|].
    intros. now apply token_contrib_revert_indep.
  Qed.

  (** Recovery uses exact token withdrawal for every pair allowed by
      [contrib_meet], including two equal contributions. *)
  Section RecoveryCorollary.
    Context {K C : Type} (prog : C -> @Component K TokenContrib C).
    Local Notation TS := TokenContrib.
    Local Notation meet := (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).

    Lemma token_covers_no_read :
      (forall c k q x, ~ OpAt TS k (Read q x) (body TS (prog c))) ->
      Covers TS prog meet.
    Proof.
      intros NR k a b (c & c' & Ha & Hb & _).
      destruct a as [e|q x]; [|exfalso; exact (NR c k q x Ha)].
      destruct b as [e'|q x]; [exact I|exfalso; exact (NR c' k q x Hb)].
    Qed.

    Context (K_eq_dec : forall x y : K, {x = y} + {x <> y}).

    Theorem token_contrib_recovery n ls (γ : @State K TS C) σ :
      Covers TS prog meet ->
      shadow_run K_eq_dec TS prog n (@init K TS C) ls (fun _ => None) = Some (γ, σ) ->
      match fibers TS γ n with Some f => is_installed TS (life TS f) = false | None => True end ->
      forall k, match binds TS γ k, σ k with
                | Some b, Some s => Permutation (bst TS b) s
                | None, None => True
                | _, _ => False
                end.
    Proof.
      intros HG HS Hn k.
      exact (summary_recovery K_eq_dec TS prog meet n ls γ σ
               token_contrib_revertible HG HS Hn k).
    Qed.
  End RecoveryCorollary.

  Theorem token_contrib_uniform_inverse : UniformInv TokenContrib.
  Proof.
    intros a t s s' after after' undo undo' out out' First Second.
    assert (One : yields (Σ := TokenContrib) a t undo) by (now exists s, after, out).
    assert (Two : yields (Σ := TokenContrib) a t undo') by (now exists s', after', out').
    destruct a.
    - apply token_put_yields in One as ->. apply token_put_yields in Two as ->. intro x. reflexivity.
    - apply token_read_yields in One as ->. apply token_read_yields in Two as ->. intro y. reflexivity.
  Qed.

  Theorem fresh_tokens_preserve_unique_ownership a t s s' undo out :
    tokens_unique s -> @run TokenContrib a t s = Some (s', undo, out) -> tokens_unique s'.
  Proof.
    intros Unique Run. destruct a; cbn [TokenContrib run token_run] in Run.
    - destruct (token_live t s) eqn:Live; [discriminate|]. injection Run as <- _ _.
      unfold tokens_unique in *. cbn [map fst]. constructor; [|exact Unique].
      intros InMap. apply token_live_iff in InMap. congruence.
    - now injection Run as <- _ _.
  Qed.

  Theorem withdraw_preserves_unique_ownership t s :
    tokens_unique s -> tokens_unique (withdraw_token t s).
  Proof.
    unfold tokens_unique, withdraw_token, EventBus.remove_tok.
    induction s as [|[u entry] rest IH]; [constructor|].
    cbn [filter fst map].
    intro Unique. inversion Unique as [|? ? Fresh Rest]; subst.
    destruct (u =? t); cbn [negb map]; [now apply IH|].
    constructor; [|now apply IH].
    intro Repeated. apply in_map_iff in Repeated as (other & Same & Member).
    apply filter_In in Member as [At _]. apply Fresh.
    apply in_map_iff. now exists other.
  Qed.

  Lemma fresh_put_accepted e t s :
    ~ In t (map fst s) ->
    @run TokenContrib (Contribute e) t s = Some ((t, e) :: s, withdraw_token t, None).
  Proof.
    intro Fresh. cbn [TokenContrib run token_run].
    destruct (token_live t s) eqn:Live; [exfalso; now apply token_live_iff in Live|reflexivity].
  Qed.

  (** The insertion test belongs to the physical representation. Every
      accepted operation projects to the actual unguarded logical step. *)
  Theorem accepted_run_erases_to_contrib a t s s' undo out :
    @run TokenContrib a t s = Some (s', undo, out) ->
    exists logical_undo, @run CS a t (erase_owned s) = Some (erase_owned s', logical_undo, out).
  Proof.
    intro Run. destruct a; cbn [TokenContrib run token_run] in Run.
    - destruct (token_live t s); [discriminate|]. injection Run as <- _ <-. eexists. reflexivity.
    - injection Run as <- _ <-. eexists. reflexivity.
  Qed.

  Lemma unique_live_token_splits_bag s t e :
    tokens_unique s -> In (t, e) s ->
    Permutation s ((t, e) :: withdraw_token t s).
  Proof.
    unfold tokens_unique. induction s as [|[u entry] rest IH]; [contradiction|].
    cbn [map fst In]. intros Unique [Head | Tail].
    - injection Head as -> ->. inversion Unique as [|? ? Fresh _]; subst.
      assert (Absent : token_live t rest = false).
      { destruct (token_live t rest) eqn:At; [|reflexivity]. now apply token_live_iff in At. }
      change (Permutation ((t,e) :: rest) ((t,e) ::
        filter (fun h : Tok * E => negb (fst h =? t)) ((t,e) :: rest))).
      cbn [filter fst]. rewrite Nat.eqb_refl. cbn [negb].
      change (Permutation ((t,e) :: rest) ((t,e) :: withdraw_token t rest)).
      now rewrite withdraw_token_when_absent.
    - inversion Unique as [|? ? NoRepeat RestUnique]; subst.
      assert (Other : t <> u) by (intro Same; subst u; apply NoRepeat; exact (in_map fst rest (t,e) Tail)).
      rewrite withdraw_token_other by exact Other.
      transitivity ((u, entry) :: (t, e) :: withdraw_token t rest);
        [apply perm_skip; now apply IH|apply perm_swap].
  Qed.

  Theorem withdraw_live_token_erases_to_one_copy s t e :
    tokens_unique s -> In (t, e) s ->
    Permutation (erase_owned (withdraw_token t s)) (rf e (erase_owned s)).
  Proof.
    intros Unique Live.
    apply Permutation_cons_inv with (a := e).
    transitivity (erase_owned s).
    - symmetry. exact (erase_owned_perm _ _ (unique_live_token_splits_bag _ _ _ Unique Live)).
    - apply rf_perm. exact (in_map snd s (t,e) Live).
  Qed.

  (** Relate the actual yielded inverses at later stores, not only the
      immediate left inverse. A stale replay of a removed token cannot stand
      for deleting an equal contribution owned by a different live token. *)
  Theorem live_undo_refines_yielded_logical_inverse a t source next undo out logical_undo current :
    @run TokenContrib a t source = Some (next, undo, out) ->
    @run CS a t (erase_owned source) = Some (erase_owned next, logical_undo, out) ->
    tokens_unique current ->
    (match a with Contribute e => In (t, e) current | Read _ _ => True end) ->
    Permutation (erase_owned (undo current)) (logical_undo (erase_owned current)).
  Proof.
    intros Actual Logical Unique Live. destruct a as [e|q x].
    - assert (Yields : yields (Σ := TokenContrib) (Contribute e) t undo) by (now exists source, next, out).
      apply token_put_yields in Yields as ->.
      change (Some (e :: erase_owned source, rf e, None) = Some (erase_owned next, logical_undo, out)) in Logical.
      injection Logical as _ <- _. now apply withdraw_live_token_erases_to_one_copy.
    - assert (Yields : yields (Σ := TokenContrib) (Read q x) t undo) by (now exists source, next, out).
      apply token_read_yields in Yields as ->.
      change (Some (erase_owned source, id, Some (resolve (erase_owned source) q x)) =
        Some (erase_owned next, logical_undo, out)) in Logical.
      now injection Logical as _ <- _.
  Qed.

  (** The semantic read still uses the caller's logical tag. Its answer
      is unchanged by entries under any other tag at a private name. *)
  Theorem token_read_keeps_logical_private_isolation s t q x :
    public x = false ->
    @run TokenContrib (Read q x) t s =
      Some (s, id, Some (resolve
        (filter (fun e => teqb Tag tag_eq_dec (etag Tag Name V e) q) (erase_owned s)) q x)).
  Proof.
    intro Private. cbn [TokenContrib run token_run].
    now rewrite (resolve_private_local Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Qed.

  Local Notation visible := (visible_to Tag Name V tag_eq_dec name_eq_dec public).

  Theorem token_write_commutes_with_read_iff_invisible e q x (write read : Tok) :
    Commute (Σ := TokenContrib) (Contribute e) write (Read q x) read <->
    visible q x e = false.
  Proof.
    split.
    - intro Commutes. destruct (visible q x e) eqn:Seen; [|reflexivity].
      specialize (Commutes []). unfold seq2 in Commutes.
      cbn [TokenContrib run token_run token_live EventBus.mem existsb erase_owned map snd] in Commutes.
      destruct Commutes as (_ & _ & Results).
      unfold Contrib.resolve, top in Results.
      cbn [filter map list_max] in Results. rewrite Seen in Results.
      cbn [filter map] in Results.
      replace (list_max [prio (eval Tag Name V e)]) with (prio (eval Tag Name V e)) in Results
        by (cbn; now rewrite Nat.max_0_r).
      rewrite Nat.eqb_refl in Results.
      discriminate Results.
    - intros Hidden s. unfold seq2. cbn [TokenContrib run token_run].
      destruct (token_live write s); [exact I|].
      assert (Equal : resolve (erase_owned ((write, e) :: s)) q x = resolve (erase_owned s) q x).
      { unfold Contrib.resolve. cbn [erase_owned map snd filter]. now rewrite Hidden. }
      split; [reflexivity|]. split; [reflexivity|now rewrite Equal].
  Qed.

  Theorem concrete_tokens_break_token_irrelevance (e : E) (t u : Tok) :
    t <> u -> ~ TokIrr TokenContrib.
  Proof.
    intros Different TokenIrrelevant.
    specialize (TokenIrrelevant (Contribute e) t u []).
    cbn [TokenContrib run token_run token_live EventBus.mem existsb] in TokenIrrelevant.
    destruct TokenIrrelevant as [States _]. change (Permutation [(t, e)] [(u, e)]) in States.
    apply Permutation_length_1_inv in States. congruence.
  Qed.

  Theorem stale_withdrawal_is_not_a_logical_inverse e t u :
    t <> u ->
    ~ Permutation (erase_owned (withdraw_token t [(u,e)])) (rf e (erase_owned [(u,e)])).
  Proof.
    intros Different.
    rewrite withdraw_token_other by exact Different.
    change (~ Permutation [e] (rf e [e])).
    rewrite rf_head. intro P. apply Permutation_length in P. discriminate.
  Qed.
End Tokenized.

Section Examples.
  Local Notation ExampleService :=
    (TokenContrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => false) id).
  Local Definition contribution : Entry nat nat nat := ((7, 9), 42).

  (** Two exact copies share a logical private tag, while their ownership
      receipts remain distinct. Withdrawing the second leaves the first. *)
  Example duplicate_contribution_withdraws_by_token :
    exists undo,
      @run ExampleService (Contribute contribution) 11 [(10, contribution)] =
        Some ([(11, contribution); (10, contribution)], undo, None) /\
      undo [(11, contribution); (10, contribution)] = [(10, contribution)] /\
      undo [(10, contribution)] = [(10, contribution)].
  Proof. exists (withdraw_token nat nat nat 11). repeat split; reflexivity. Qed.

  Example private_read_uses_logical_tag_not_execution_token :
    @run ExampleService (Read 7 9) 99 [(11, contribution)] =
      Some ([(11, contribution)], id, Some (ROne 7 42)) /\
    @run ExampleService (Read 11 9) 99 [(11, contribution)] =
      Some ([(11, contribution)], id, Some RAbsent).
  Proof. split; reflexivity. Qed.

  (** Both consumers depend on key 0 and contribute the same logical
      entry. Core allocates their operation tokens independently. *)
  Local Definition duplicate_table (c : nat) : @Component nat ExampleService nat :=
    match c with
    | 0 => mkComponent [] [0] (PProvide (Σ := ExampleService) 0 [] PDone) []
    | S _ => mkComponent [0] []
               (POp (Σ := ExampleService) 0 (Contribute contribution) (fun _ => PDone)) []
    end.

  Local Definition load_duplicates : list (@Label nat) :=
    [OInsert 0; OInsert 1; OInsert 2;
     LBegin 0; LStep 0; LStep 0;
     LBegin 1; LStep 1; LStep 1;
     LBegin 2; LStep 2; LStep 2].

  Local Definition remove_first_consumer : list (@Label nat) :=
    [ODispose 1; LLeave 1; LUndo 1; LUnloaded 1; LRemove 1].

  Local Definition contribution_store (γ : @State nat ExampleService nat) :=
    option_map (bst ExampleService) (binds ExampleService γ 0).

  Example duplicate_table_covers_recovery :
    Covers ExampleService duplicate_table
      (contrib_meet nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => false) id).
  Proof.
    apply token_covers_no_read.
    intros c k q x H.
    assert (NoDone : ~ OpAt ExampleService k (Read q x) (@PDone nat ExampleService nat))
      by (intros AtDone; inversion AtDone).
    destruct c; cbn [duplicate_table body] in H; inversion H; subst;
      try discriminate; apply NoDone; assumption.
  Qed.

  Example duplicate_contributions_have_distinct_core_tokens :
    match run_labels Nat.eq_dec ExampleService duplicate_table
            (@init nat ExampleService nat) load_duplicates with
    | Some γ => contribution_store γ
    | None => None
    end = Some [(5, contribution); (4, contribution)].
  Proof. vm_compute. reflexivity. Qed.

  (** The shadow skips the first consumer's operation and inverse. The
      real run removes that consumer and leaves the second one installed. *)
  Example duplicate_contributions_recover_in_core :
    match shadow_run Nat.eq_dec ExampleService duplicate_table 1
            (@init nat ExampleService nat) (load_duplicates ++ remove_first_consumer)
            (fun _ => None) with
    | Some (γ, σ) =>
        contribution_store γ = Some [(5, contribution)] /\
        σ 0 = Some [(5, contribution)] /\
        fibers ExampleService γ 1 = None /\
        match fibers ExampleService γ 2 with
        | Some f => is_installed ExampleService (life ExampleService f) = true
        | None => False
        end
    | None => False
    end.
  Proof. vm_compute. repeat split; reflexivity. Qed.
End Examples.

Print Assumptions token_contrib_well_behaved.
Print Assumptions token_contrib_revertible.
Print Assumptions token_covers_no_read.
Print Assumptions token_contrib_recovery.
Print Assumptions token_contrib_uniform_inverse.
Print Assumptions fresh_tokens_preserve_unique_ownership.
Print Assumptions withdraw_preserves_unique_ownership.
Print Assumptions accepted_run_erases_to_contrib.
Print Assumptions live_undo_refines_yielded_logical_inverse.
Print Assumptions token_read_keeps_logical_private_isolation.
Print Assumptions concrete_tokens_break_token_irrelevance.
Print Assumptions stale_withdrawal_is_not_a_logical_inverse.
Print Assumptions token_write_commutes_with_read_iff_invisible.
Print Assumptions duplicate_table_covers_recovery.
Print Assumptions duplicate_contributions_have_distinct_core_tokens.
Print Assumptions duplicate_contributions_recover_in_core.
