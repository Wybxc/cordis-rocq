(** * A rank certificate for lexical private dependencies

    A private dependency points to one declared ancestor. Its rank already
    increases along the ancestry path. Global dependencies still require an
    edge from every matching exporter. This module turns those two facts
    into a [KAbove] certificate for a context-indexed, renamed table.

    The certificate leaves [Scoped.kstep] and its existing theorems intact.
    It provides a table construction, exact private-key lookup, and rank and
    program-bound transport. A compiler using the construction is responsible
    for selecting root and child contexts in its execution correspondence. *)
From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Service Calculus Progress Termination.
From CordisKeys Require Import Scoped ScopedTerm.
Import ListNotations.

Inductive LexicalName (N C : Type) :=
| PublicName (name : N)
| PrivateName (provider : C) (name : N)
| VacantName (name : N).
Arguments PublicName {N C} _.
Arguments PrivateName {N C} _ _.
Arguments VacantName {N C} _.

Definition lexical_name_eq_dec {N C}
    (N_eq_dec : forall a b : N, {a = b} + {a <> b})
    (C_eq_dec : forall a b : C, {a = b} + {a <> b}) :
    forall a b : LexicalName N C, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Section LexicalRank.
  Context {N C : Type} (N_eq_dec : forall a b : N, {a = b} + {a <> b}).
  Context (Σ : Service) (source_table : C -> @Scoped.XComponent N Σ C).

  Local Notation privs c := (Scoped.xprivs Σ (source_table c)).
  Local Notation exports c := (Scoped.xexports Σ (source_table c)).
  Local Notation deps c := (Scoped.xdeps Σ (source_table c)).
  Local Notation creates := (ScopedTerm.KSpawns Σ source_table).
  Local Notation Name := (LexicalName N C).
  Local Notation has_private c name := (Scoped.nmem N_eq_dec name (privs c)).

  (** Both possible program spawns and reaction handlers are included in
      [creates]. Private declarations create no edge between two unrelated
      branches that happen to use the same source name. *)
  Definition LexicalAbove (provider consumer : C) : Prop :=
    creates provider consumer \/
    exists name, In name (exports provider) /\ In (Scoped.Global name) (deps consumer).

  Lemma lexical_above_is_above provider consumer :
    LexicalAbove provider consumer -> ScopedTerm.KAbove Σ source_table provider consumer.
  Proof.
    intros [Spawn|(name & Export & Global)]; [now right|].
    left. exists name. split.
    - unfold Scoped.xprovs. apply in_or_app. now right.
    - apply in_map_iff. exists (Scoped.Global name). auto.
  Qed.

  (** An ancestry has its nearest predecessor first. A contextual component
      can occur in several ancestries if several parents can create it. *)
  Inductive ContextOf (roots : C -> Prop) : C -> list C -> Prop :=
  | RootContext c : roots c -> ContextOf roots c []
  | ChildContext parent child ancestry :
      ContextOf roots parent ancestry -> creates parent child ->
      ContextOf roots child (parent :: ancestry).

  Definition nearest_private (name : N) (ancestry : list C) : option C :=
    find (fun provider => has_private provider name) ancestry.

  Lemma nearest_private_declares_name name ancestry provider :
    nearest_private name ancestry = Some provider ->
    In provider ancestry /\ In name (privs provider).
  Proof.
    intros Found. apply find_some in Found as [Here Provides]. split; [exact Here|].
    now apply ScopedTerm.nmem_In in Provides.
  Qed.

  Definition local_name (ancestry : list C) (name : N) : Name :=
    match nearest_private name ancestry with
    | Some provider => PrivateName provider name
    | None => VacantName name
    end.

  Definition rekey_dependency (ancestry : list C) (dep : @Scoped.Dep N) : @Scoped.Dep Name :=
    match dep with
    | Scoped.Local name => Scoped.Local (local_name ancestry name)
    | Scoped.Global name => Scoped.Global (PublicName name)
    end.

  Section Environment.
    Context (C_eq_dec : forall a b : C, {a = b} + {a <> b}).
    Local Notation name_eq := (lexical_name_eq_dec N_eq_dec C_eq_dec).
    Local Notation Frame := (C * Scoped.Scope)%type.

    Definition source_environment (frames : list Frame) : @Scoped.Env N :=
      flat_map (fun '(c, scope) => map (fun name => (name, scope)) (privs c)) frames.

    Definition rekey_environment (frames : list Frame) : @Scoped.Env Name :=
      flat_map (fun '(c, scope) => map (fun name => (PrivateName c name, scope)) (privs c)) frames.

    Definition nearest_frame (name : N) (frames : list Frame) : option Frame :=
      find (fun frame => has_private (fst frame) name) frames.

    Lemma nearest_owner_projection name frames :
      nearest_private name (map fst frames) = option_map fst (nearest_frame name frames).
    Proof.
      induction frames as [|[provider scope] rest IH]; [reflexivity|].
      cbn [nearest_private nearest_frame map find fst].
      destruct (has_private provider name); [reflexivity|exact IH].
    Qed.

    Lemma assoc_append {A} (eq_dec : forall a b : A, {a = b} + {a <> b})
        name (front rest : @Scoped.Env A) :
      Scoped.assoc eq_dec name (front ++ rest) =
      match Scoped.assoc eq_dec name front with
      | Some scope => Some scope
      | None => Scoped.assoc eq_dec name rest
      end.
    Proof.
      induction front as [|[key scope] tail IH]; [reflexivity|].
      cbn [app Scoped.assoc]. now destruct (Scoped.neqb eq_dec name key).
    Qed.

    Lemma assoc_source_frame name names scope :
      Scoped.assoc N_eq_dec name (map (fun entry => (entry, scope)) names) =
      if Scoped.nmem N_eq_dec name names then Some scope else None.
    Proof.
      induction names as [|key rest IH]; [reflexivity|].
      cbn [map Scoped.assoc Scoped.nmem existsb]. rewrite IH.
      unfold Scoped.nmem. now destruct (Scoped.neqb N_eq_dec name key).
    Qed.

    Lemma private_neqb p q name other :
      Scoped.neqb name_eq (PrivateName p name) (PrivateName q other) =
      (if C_eq_dec p q then Scoped.neqb N_eq_dec name other else false).
    Proof.
      unfold Scoped.neqb.
      destruct (C_eq_dec p q) as [Same|Different].
      - subst q. destruct (N_eq_dec name other) as [Same|Different].
        + subst other. destruct (name_eq (PrivateName p name) (PrivateName p name)); congruence.
        + destruct (name_eq (PrivateName p name) (PrivateName p other)); congruence.
      - destruct (name_eq (PrivateName p name) (PrivateName q other)); congruence.
    Qed.

    Lemma assoc_private_frame name names provider origin scope :
      Scoped.assoc name_eq (PrivateName provider name)
        (map (fun entry => (PrivateName origin entry, scope)) names) =
      if (if C_eq_dec provider origin then Scoped.nmem N_eq_dec name names else false)
      then Some scope else None.
    Proof.
      induction names as [|key rest IH]; [now destruct (C_eq_dec provider origin)|].
      cbn [map Scoped.assoc Scoped.nmem existsb]. rewrite private_neqb, IH.
      unfold Scoped.nmem. destruct (C_eq_dec provider origin); [|reflexivity].
      now destruct (Scoped.neqb N_eq_dec name key).
    Qed.

    Lemma assoc_vacant_frame source name names scope :
      Scoped.assoc name_eq (VacantName name)
        (map (fun entry => (PrivateName source entry, scope)) names) = None.
    Proof.
      induction names as [|key rest IH]; [reflexivity|].
      cbn [map Scoped.assoc]. unfold Scoped.neqb.
      destruct (name_eq (VacantName name) (PrivateName source key)); [discriminate|exact IH].
    Qed.

    Lemma assoc_vacant_environment name frames :
      Scoped.assoc name_eq (VacantName name) (rekey_environment frames) = None.
    Proof.
      induction frames as [|[provider scope] rest IH]; [reflexivity|].
      cbn [rekey_environment flat_map]. now rewrite assoc_append, assoc_vacant_frame.
    Qed.

    Lemma nearest_source_scope name frames :
      Scoped.assoc N_eq_dec name (source_environment frames) =
      option_map snd (nearest_frame name frames).
    Proof.
      induction frames as [|[provider scope] rest IH]; [reflexivity|].
      cbn [source_environment flat_map nearest_frame find fst].
      rewrite assoc_append, assoc_source_frame.
      now destruct (has_private provider name).
    Qed.

    Lemma nearest_private_scope name frames provider scope :
      nearest_frame name frames = Some (provider, scope) ->
      Scoped.assoc name_eq (PrivateName provider name) (rekey_environment frames) = Some scope.
    Proof.
      induction frames as [|[origin current_scope] rest IH]; [discriminate|].
      cbn [nearest_frame find fst rekey_environment flat_map].
      rewrite assoc_append, assoc_private_frame.
      destruct (has_private origin name).
      - intros [= <- <-]. destruct (C_eq_dec origin origin); congruence.
      - destruct (C_eq_dec provider origin); apply IH.
    Qed.

    Theorem rekey_environment_preserves_local_lookup name frames :
      Scoped.assoc name_eq (local_name (map fst frames) name) (rekey_environment frames) =
      Scoped.assoc N_eq_dec name (source_environment frames).
    Proof.
      unfold local_name. rewrite nearest_owner_projection, nearest_source_scope.
      destruct (nearest_frame name frames) as [[provider scope]|] eqn:Nearest.
      - now apply nearest_private_scope.
      - apply assoc_vacant_environment.
    Qed.

    (** The key keeps the actual provider's scope, even when the same source
        name is shadowed. A missing local name keeps the empty scope. *)
    Theorem rekey_local_dependency_keeps_scope {Clone : Type} name frames
        (original : @Scoped.XC N C) (renamed : @Scoped.XC Name Clone) :
      Scoped.env original = source_environment frames ->
      Scoped.env renamed = rekey_environment frames ->
      Scoped.dkey name_eq renamed (rekey_dependency (map fst frames) (Scoped.Local name)) =
      (fst (Scoped.dkey N_eq_dec original (Scoped.Local name)), local_name (map fst frames) name).
    Proof.
      intros Source Renamed. cbn [Scoped.dkey rekey_dependency].
      unfold Scoped.assoc_or. now rewrite Source, Renamed, rekey_environment_preserves_local_lookup.
    Qed.
  End Environment.

  Section Ranks.
    Context (rank : C -> nat).
    Hypothesis increases : forall a b, LexicalAbove a b -> rank a < rank b.

    Lemma ancestor_rank roots source ancestry provider :
      ContextOf roots source ancestry -> In provider ancestry -> rank provider < rank source.
    Proof.
      intros Valid. induction Valid as [source _|parent source tail Valid IH Spawn].
      - contradiction.
      - intros [<-|Later]; [apply increases; now left|].
        eapply Nat.lt_trans; [now apply IH|apply increases; now left].
    Qed.

    Theorem context_depth_is_bounded roots source ancestry :
      ContextOf roots source ancestry -> length ancestry <= rank source.
    Proof.
      induction 1 as [source _|parent source tail Valid IH Spawn]; [apply Nat.le_0_l|].
      pose proof (increases parent source (or_introl Spawn)). cbn [length]. lia.
    Qed.

    Context {Clone : Type} (roots : C -> Prop).
    Context (source : Clone -> C) (ancestry : Clone -> list C).
    Context (child : Clone -> C -> Clone) (slot : Clone -> nat).
    Hypothesis valid_contexts : forall clone, ContextOf roots (source clone) (ancestry clone).
    Hypothesis child_source : forall a b,
      creates (source a) b -> source (child a b) = b.

    Definition own_name c name : Name :=
      if has_private c name then PrivateName c name else PublicName name.

    Definition operation_name a name : Name :=
      match find (fun dep => Scoped.neqb N_eq_dec (Scoped.dname dep) name) (deps (source a)) with
      | Some dep => Scoped.dname (rekey_dependency (ancestry a) dep)
      | None => own_name (source a) name
      end.

    Fixpoint rekey_program a (program : @Prog N Σ C) : @Prog Name Σ Clone :=
      match program with
      | PDone => PDone
      | PFail => PFail
      | POp name arg cont => POp (operation_name a name) arg (fun out => rekey_program a (cont out))
      | PProvide name state rest => PProvide (own_name (source a) name) state (rekey_program a rest)
      | PSpawn b rest => PSpawn (child a b) (rekey_program a rest)
      end.

    Lemma rekey_program_keeps_bound a bound program :
      Termination.Bounded Σ bound program ->
      Termination.Bounded Σ bound (rekey_program a program).
    Proof. induction 1; cbn [rekey_program]; constructor; auto. Qed.

    Lemma rekey_program_spawns_from_source a program b :
      SpawnIn Σ b (rekey_program a program) ->
      exists original, SpawnIn Σ original program /\ b = child a original.
    Proof.
      induction program as [| |name arg cont IH|name state rest IH|original rest IH];
        cbn [rekey_program]; intros Spawn; inversion Spawn; subst.
      - match goal with
        | Here : SpawnIn _ _ (rekey_program a (cont ?out)) |- _ =>
            destruct (IH out Here) as (src & Source & ->); exists src; split;
              [eapply spi_op; exact Source|reflexivity]
        end.
      - match goal with
        | Here : SpawnIn _ _ (rekey_program a rest) |- _ =>
            destruct (IH Here) as (src & Source & ->); exists src; split;
              [now apply spi_prov|reflexivity]
        end.
      - exists original. split; [apply spi_here|reflexivity].
      - match goal with
        | Here : SpawnIn _ _ (rekey_program a rest) |- _ =>
            destruct (IH Here) as (src & Source & ->); exists src; split;
              [now apply spi_spawn|reflexivity]
        end.
    Qed.

    Definition rekey_table a : @Scoped.XComponent Name Σ Clone :=
      @Scoped.mkX Name Σ Clone
        (map (rekey_dependency (ancestry a)) (deps (source a)))
        (map (PrivateName (source a)) (privs (source a)))
        (map PublicName (exports (source a)))
        (fun name => match name with PublicName original => Scoped.xprio Σ (source_table (source a)) original
                                    | _ => 0 end)
        (rekey_program a (Scoped.xbody Σ (source_table (source a))))
        (map (child a) (Scoped.xreacts Σ (source_table (source a)))) (slot a).

    Section Operations.
      Context (C_eq_dec : forall a b : C, {a = b} + {a <> b}).
      Local Notation name_eq := (lexical_name_eq_dec N_eq_dec C_eq_dec).

      Definition rekey_selection (selected : @Scoped.Env N) : @Scoped.Env Name :=
        map (fun '(name, scope) => (PublicName name, scope)) selected.

      Lemma rekey_selection_keeps_global_lookup name selected :
        Scoped.assoc name_eq (PublicName name) (rekey_selection selected) =
        Scoped.assoc N_eq_dec name selected.
      Proof.
        induction selected as [|[key scope] rest IH]; [reflexivity|].
        cbn [rekey_selection map Scoped.assoc]. unfold Scoped.neqb.
        destruct (N_eq_dec name key) as [Same|Different].
        - subst key. destruct (name_eq (PublicName name) (PublicName name)); congruence.
        - destruct (name_eq (PublicName name) (PublicName key)) as [Eq|Ne].
          + injection Eq. contradiction.
          + exact IH.
      Qed.

      Definition original_name (name : Name) : N :=
        match name with PublicName y | PrivateName _ y | VacantName y => y end.

      Lemma rekey_dependency_keeps_name path dep :
        original_name (Scoped.dname (rekey_dependency path dep)) = Scoped.dname dep.
      Proof.
        destruct dep as [name|name]; [|reflexivity].
        unfold rekey_dependency, local_name.
        now destruct (nearest_private name path).
      Qed.

      Lemma operation_name_keeps_name a name :
        original_name (operation_name a name) = name.
      Proof.
        unfold operation_name.
        destruct (find (fun dep => Scoped.neqb N_eq_dec (Scoped.dname dep) name)
                       (deps (source a))) as [dep|] eqn:Found.
        - rewrite rekey_dependency_keeps_name.
          apply find_some in Found as [_ Equal]. unfold Scoped.neqb in Equal.
          now destruct (N_eq_dec (Scoped.dname dep) name).
        - unfold own_name. now destruct (has_private (source a) name).
      Qed.

      Lemma find_keeps_first_named_dependency path (dependencies : list (@Scoped.Dep N)) name renamed :
        original_name renamed = name ->
        (forall dep,
           find (fun d => Scoped.neqb N_eq_dec (Scoped.dname d) name) dependencies = Some dep ->
           renamed = Scoped.dname (rekey_dependency path dep)) ->
        find (fun d => Scoped.neqb name_eq (Scoped.dname d) renamed)
             (map (rekey_dependency path) dependencies) =
        option_map (rekey_dependency path)
          (find (fun d => Scoped.neqb N_eq_dec (Scoped.dname d) name) dependencies).
      Proof.
        intros Named. induction dependencies as [|dep rest IH]; [reflexivity|].
        cbn [map find].
        destruct (Scoped.neqb N_eq_dec (Scoped.dname dep) name) eqn:Head;
          intros Chosen.
        - specialize (Chosen dep eq_refl). rewrite Chosen.
          unfold Scoped.neqb.
          destruct (name_eq (Scoped.dname (rekey_dependency path dep))
                            (Scoped.dname (rekey_dependency path dep))); [reflexivity|contradiction].
        - assert (NoMatch : Scoped.neqb name_eq (Scoped.dname (rekey_dependency path dep)) renamed = false).
          { unfold Scoped.neqb. destruct (name_eq _ _) as [Same|Other]; [|reflexivity].
            apply (f_equal original_name) in Same.
            rewrite rekey_dependency_keeps_name, Named in Same.
            unfold Scoped.neqb in Head. destruct (N_eq_dec (Scoped.dname dep) name); congruence. }
          rewrite NoMatch. now apply IH.
      Qed.

      (** The actual dependency-first operation lookup commutes at the
          level of the chosen scope. [sel] is a captured global selection;
          this result does not require re-running the candidate resolver. *)
      Theorem rekey_operation_keeps_scope a name frames
          (original : @Scoped.XC N C) (renamed : @Scoped.XC Name Clone) :
        Scoped.base original = source a ->
        Scoped.base renamed = a ->
        ancestry a = map fst frames ->
        Scoped.env original = source_environment frames ->
        Scoped.env renamed = rekey_environment frames ->
        Scoped.sel renamed = rekey_selection (Scoped.sel original) ->
        Scoped.scope renamed = Scoped.scope original ->
        Scoped.keyof name_eq Σ rekey_table renamed (operation_name a name) =
        (fst (Scoped.keyof N_eq_dec Σ source_table original name), operation_name a name).
      Proof.
        intros OldBase NewBase Ancestry OldEnv NewEnv Selection OwnScope.
        unfold Scoped.keyof. rewrite OldBase, NewBase. cbn [rekey_table Scoped.xdeps].
        rewrite (find_keeps_first_named_dependency (ancestry a) (deps (source a))
                   name (operation_name a name)).
        - unfold operation_name.
          destruct (find (fun d => Scoped.neqb N_eq_dec (Scoped.dname d) name)
                         (deps (source a))) as [[local|global]|] eqn:Find;
            cbn [option_map].
          + rewrite Ancestry.
            exact (rekey_local_dependency_keeps_scope C_eq_dec local frames original renamed OldEnv NewEnv).
          + cbn [rekey_dependency Scoped.dname Scoped.dkey]. unfold Scoped.assoc_or.
            now rewrite Selection, rekey_selection_keeps_global_lookup.
          + now rewrite OwnScope.
        - apply operation_name_keeps_name.
        - intros dep Found. unfold operation_name. now rewrite Found.
      Qed.
    End Operations.

    Lemma rekey_table_spawns_only_source_children a b :
      ScopedTerm.KSpawns Σ rekey_table a b -> creates (source a) (source b).
    Proof.
      intros [Spawn|Handler].
      - cbn [rekey_table Scoped.xbody] in Spawn.
        destruct (rekey_program_spawns_from_source _ _ _ Spawn) as (original & Source & ->).
        assert (Creates : creates (source a) original) by now left.
        now rewrite child_source by exact Creates.
      - cbn [rekey_table Scoped.xreacts] in Handler.
        apply in_map_iff in Handler as (original & <- & Source).
        assert (Creates : creates (source a) original) by now right.
        now rewrite child_source by exact Creates.
    Qed.

    Theorem contextual_rank_recovers_kabove a b :
      ScopedTerm.KAbove Σ rekey_table a b -> rank (source a) < rank (source b).
    Proof.
      intros [(name & Provided & Required)|Spawn].
      - unfold Scoped.xprovs in Provided.
        cbn [rekey_table Scoped.xprivs Scoped.xexports] in Provided.
        cbn [rekey_table Scoped.xdeps] in Required. rewrite map_map in Required.
        apply in_map_iff in Required as (dep & Key & Requirement).
        apply in_app_iff in Provided as [Private|Public].
        + apply in_map_iff in Private as (provided & <- & Priv).
          destruct dep as [required|global]; cbn [rekey_dependency Scoped.dname] in Key; [|discriminate].
          unfold local_name in Key.
          destruct (nearest_private required (ancestry b)) as [provider|] eqn:Nearest; [|discriminate].
          injection Key as -> _. apply nearest_private_declares_name in Nearest as [Here _].
          eapply ancestor_rank; [apply valid_contexts|exact Here].
        + apply in_map_iff in Public as (provided & <- & Export).
          destruct dep as [required|global]; cbn [rekey_dependency Scoped.dname] in Key.
          * unfold local_name in Key. now destruct (nearest_private required (ancestry b)).
          * injection Key as <-. apply increases; right. now exists global.
      - apply increases; left. now apply rekey_table_spawns_only_source_children in Spawn.
    Qed.

    Section Termination.
      Context (C_eq_dec : forall a b : C, {a = b} + {a <> b}).
      Context (clone_eq_dec : forall a b : Clone, {a = b} + {a <> b}).
      Local Notation name_eq := (lexical_name_eq_dec N_eq_dec C_eq_dec).
      Context (body_bound rank_bound : nat).
      Hypothesis bounded_bodies :
        forall c, Termination.Bounded Σ body_bound (Scoped.xbody Σ (source_table c)).
      Hypothesis bounded_ranks : forall c, rank c <= rank_bound.

      (** Existing termination can be instantiated on the constructed
          table. Reachability is for executions of that table. *)
      Corollary contextual_clones_terminate (state : @State (Scoped.Key (N := Name)) Σ
                                                        (@Scoped.XC Name Clone)) :
        Scoped.KReachable name_eq Σ rekey_table state ->
        Acc (ScopedTerm.KLStepRel name_eq Σ rekey_table body_bound) state.
      Proof.
        intro Reachable.
        assert (Bound : forall clone, Termination.Bounded Σ body_bound
                           (Scoped.xbody Σ (rekey_table clone))).
        { intro clone. cbn [rekey_table Scoped.xbody].
          now apply rekey_program_keeps_bound. }
        exact (ScopedTerm.ktermination_reachable name_eq Σ clone_eq_dec rekey_table
                 body_bound Bound (fun a => rank (source a)) rank_bound
                 contextual_rank_recovers_kabove (fun a => bounded_ranks (source a)) state Reachable).
      Qed.
    End Termination.
  End Ranks.
End LexicalRank.

Print Assumptions rekey_environment_preserves_local_lookup.
Print Assumptions rekey_local_dependency_keeps_scope.
Print Assumptions rekey_program_keeps_bound.
Print Assumptions rekey_operation_keeps_scope.
Print Assumptions contextual_rank_recovers_kabove.

Print Assumptions contextual_clones_terminate.
