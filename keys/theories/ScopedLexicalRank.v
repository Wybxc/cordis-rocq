(** * A rank certificate for lexical dependencies

    An exporting ancestor has one public-named provision. Its subtree still
    reaches it lexically, while global dependencies use the selected exporter.
    A purely private dependency points to a proper ancestor, whose rank
    increases along the ancestry path.

    The certificate leaves [Scoped.kstep] intact and transports bounds and
    rank to the contextual table. Lookup and selection correspondence have
    explicit environment and state premises. *)
From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Service Calculus Progress Termination Confluence.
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

  Local Notation has_export c name := (Scoped.nmem N_eq_dec name (exports c)).

  Definition original_name (name : Name) : N :=
    match name with PublicName y | PrivateName _ y | VacantName y => y end.

  (** Export is another way to reach the same physical provision. *)
  Definition own_name c name : Name :=
    if has_export c name then PublicName name
    else if has_private c name then PrivateName c name else PublicName name.

  Lemma own_name_keeps_original c name :
    original_name (own_name c name) = name.
  Proof. unfold own_name. now destruct (has_export c name), (has_private c name). Qed.

  Lemma name_membership name names :
    Scoped.nmem N_eq_dec name names = true <-> In name names.
  Proof.
    split; [apply ScopedTerm.nmem_In|].
    intro InNames. unfold Scoped.nmem. apply existsb_exists. exists name.
    split; [exact InNames|]. unfold Scoped.neqb. now destruct (N_eq_dec name name).
  Qed.

  Lemma exported_own_name c name :
    In name (exports c) -> own_name c name = PublicName name.
  Proof. intro Export. apply name_membership in Export. unfold own_name. now rewrite Export. Qed.

  Definition local_name (ancestry : list C) (name : N) : Name :=
    match nearest_private name ancestry with
    | Some provider => own_name provider name
    | None => VacantName name
    end.

  Definition uses_public_name (roots : C -> Prop) consumer name : Prop :=
    In (Scoped.Global name) (deps consumer) \/
    In (Scoped.Local name) (deps consumer) /\
    exists ancestry provider, ContextOf roots consumer ancestry /\
      nearest_private name ancestry = Some provider /\ In name (exports provider).

  (** A name-based public edge can arise from a global dependency or from
      a local dependency whose nearest ancestor exports the same name in
      some valid context. A purely private local use introduces no such edge. *)
  Definition LexicalAbove (roots : C -> Prop) (provider consumer : C) : Prop :=
    creates provider consumer \/
    exists name, In name (exports provider) /\ uses_public_name roots consumer name.

  Lemma lexical_above_is_above roots provider consumer :
    LexicalAbove roots provider consumer -> ScopedTerm.KAbove Σ source_table provider consumer.
  Proof.
    intros [Spawn|(name & Export & Use)]; [now right|].
    left. exists name. split.
    - unfold Scoped.xprovs. apply in_or_app. now right.
    - destruct Use as [Global|(Local & _)]; apply in_map_iff.
      + exists (Scoped.Global name). auto.
      + exists (Scoped.Local name). auto.
  Qed.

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
      flat_map (fun '(c, scope) => map (fun name => (own_name c name, scope)) (privs c)) frames.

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

    Lemma own_neqb origin name other :
      Scoped.neqb name_eq (own_name origin name) (own_name origin other) =
      Scoped.neqb N_eq_dec name other.
    Proof.
      unfold Scoped.neqb.
      destruct (N_eq_dec name other) as [->|Different].
      - now destruct (name_eq (own_name origin other) (own_name origin other)).
      - destruct (name_eq _ _) as [Same|_]; [|reflexivity].
        apply (f_equal original_name) in Same.
        now rewrite !own_name_keeps_original in Same.
    Qed.

    Lemma assoc_own_frame name names origin scope :
      Scoped.assoc name_eq (own_name origin name)
        (map (fun entry => (own_name origin entry, scope)) names) =
      if Scoped.nmem N_eq_dec name names then Some scope else None.
    Proof.
      induction names as [|key rest IH]; [reflexivity|].
      cbn [map Scoped.assoc Scoped.nmem existsb]. rewrite own_neqb, IH.
      unfold Scoped.nmem. now destruct (Scoped.neqb N_eq_dec name key).
    Qed.

    Lemma assoc_no_original_name transformed names origin scope :
      ~ In (original_name transformed) names ->
      Scoped.assoc name_eq transformed
        (map (fun entry => (own_name origin entry, scope)) names) = None.
    Proof.
      induction names as [|key rest IH]; [reflexivity|].
      cbn [In map Scoped.assoc]. intro Absent. unfold Scoped.neqb.
      destruct (name_eq _ _) as [Same|_].
      - apply (f_equal original_name) in Same. rewrite own_name_keeps_original in Same.
        exfalso. apply Absent. now left.
      - apply IH. tauto.
    Qed.

    Lemma assoc_vacant_frame source name names scope :
      Scoped.assoc name_eq (VacantName name)
        (map (fun entry => (own_name source entry, scope)) names) = None.
    Proof.
      induction names as [|key rest IH]; [reflexivity|].
      cbn [map Scoped.assoc]. unfold Scoped.neqb.
      destruct (name_eq _ _) as [Same|_]; [|exact IH].
      unfold own_name in Same.
      now destruct (has_export source key), (has_private source key).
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

    Lemma nearest_provider_scope name frames provider scope :
      nearest_frame name frames = Some (provider, scope) ->
      Scoped.assoc name_eq (own_name provider name) (rekey_environment frames) = Some scope.
    Proof.
      induction frames as [|[origin current_scope] rest IH]; [discriminate|].
      cbn [nearest_frame find fst rekey_environment flat_map].
      rewrite assoc_append. destruct (has_private origin name) eqn:Private.
      - intros [= <- <-]. now rewrite assoc_own_frame, Private.
      - rewrite assoc_no_original_name; [apply IH|].
        rewrite own_name_keeps_original. intro Here.
        apply name_membership in Here. congruence.
    Qed.

    Theorem rekey_environment_preserves_local_lookup name frames :
      Scoped.assoc name_eq (local_name (map fst frames) name) (rekey_environment frames) =
      Scoped.assoc N_eq_dec name (source_environment frames).
    Proof.
      unfold local_name. rewrite nearest_owner_projection, nearest_source_scope.
      destruct (nearest_frame name frames) as [[provider scope]|] eqn:Nearest.
      - now apply nearest_provider_scope.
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
    (** The ancestor's exported provision and the local dependency name the
        same physical key, regardless of the global selection. *)
    Theorem rekeyed_exported_ancestor_is_the_local_key {Clone : Type}
        name frames provider scope (renamed : @Scoped.XC Name Clone) :
      nearest_frame name frames = Some (provider, scope) ->
      In name (exports provider) ->
      Scoped.env renamed = rekey_environment frames ->
      Scoped.dkey name_eq renamed (rekey_dependency (map fst frames) (Scoped.Local name)) =
        (scope, PublicName name).
    Proof.
      intros Nearest Export Environment. cbn [rekey_dependency Scoped.dkey].
      unfold Scoped.assoc_or. rewrite Environment, rekey_environment_preserves_local_lookup,
        nearest_source_scope, Nearest. cbn [option_map snd].
      unfold local_name. rewrite nearest_owner_projection, Nearest. cbn [option_map fst].
      now rewrite exported_own_name.
    Qed.
  End Environment.

  Section Ranks.
    Context (rank : C -> nat) (roots : C -> Prop).
    Hypothesis increases : forall a b, LexicalAbove roots a b -> rank a < rank b.

    Lemma ancestor_rank source ancestry provider :
      ContextOf roots source ancestry -> In provider ancestry -> rank provider < rank source.
    Proof.
      intros Valid. induction Valid as [source _|parent source tail Valid IH Spawn].
      - contradiction.
      - intros [<-|Later]; [apply increases; now left|].
        eapply Nat.lt_trans; [now apply IH|apply increases; now left].
    Qed.

    Theorem context_depth_is_bounded source ancestry :
      ContextOf roots source ancestry -> length ancestry <= rank source.
    Proof.
      induction 1 as [source _|parent source tail Valid IH Spawn]; [apply Nat.le_0_l|].
      pose proof (increases parent source (or_introl Spawn)). cbn [length]. lia.
    Qed.

    Context {Clone : Type}.
    Context (source : Clone -> C) (ancestry : Clone -> list C).
    Context (child : Clone -> C -> Clone) (slot : Clone -> nat).
    Hypothesis valid_contexts : forall clone, ContextOf roots (source clone) (ancestry clone).
    Hypothesis child_source : forall a b,
      creates (source a) b -> source (child a b) = b.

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

    Lemma rekey_program_preserves_source_spawns a program b :
      SpawnIn Σ b program -> SpawnIn Σ (child a b) (rekey_program a program).
    Proof.
      induction 1; cbn [rekey_program];
        eauto using spi_op, spi_prov, spi_here, spi_spawn.
    Qed.

    Definition rekey_table a : @Scoped.XComponent Name Σ Clone :=
      @Scoped.mkX Name Σ Clone
        (map (rekey_dependency (ancestry a)) (deps (source a)))
        (map (own_name (source a)) (privs (source a)))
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

      Lemma rekey_dependency_keeps_name path dep :
        original_name (Scoped.dname (rekey_dependency path dep)) = Scoped.dname dep.
      Proof.
        destruct dep as [name|name]; [|reflexivity].
        unfold rekey_dependency, local_name.
        destruct (nearest_private name path); [apply own_name_keeps_original|reflexivity].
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
        - apply own_name_keeps_original.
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

      Lemma public_name_eqb name other :
        Scoped.neqb name_eq (PublicName name) (PublicName other) =
        Scoped.neqb N_eq_dec name other.
      Proof.
        unfold Scoped.neqb.
        destruct (N_eq_dec name other) as [->|Different].
        - now destruct (name_eq (PublicName other) (PublicName other)).
        - destruct (name_eq (PublicName name) (PublicName other)); congruence.
      Qed.

      Lemma rekey_exports_keep_membership name declared :
        Scoped.nmem name_eq (PublicName name) (map PublicName declared) =
        Scoped.nmem N_eq_dec name declared.
      Proof.
        unfold Scoped.nmem. induction declared as [|n rest IH]; [reflexivity|].
        cbn [map existsb]. now rewrite public_name_eqb, IH.
      Qed.

      Local Abbreviation SourceState := (@State (@Scoped.Key N) Σ (@Scoped.XC N C)).
      Local Abbreviation RenamedState := (@State (@Scoped.Key Name) Σ (@Scoped.XC Name Clone)).

      (** Candidate correspondence needs the same enumerated fiber IDs and
          corresponding visible binding IDs at their actual scopes. This is
          a condition on a pair of states, not a reachability assumption. *)
      Definition rekey_visible_providers (original : SourceState) (renamed : RenamedState) : Prop :=
        next Σ renamed = next Σ original /\
        forall id, match fibers Σ original id, fibers Σ renamed id with
        | Some old, Some new =>
            let oldc := comp Σ old in
            let newc := comp Σ new in
            source (Scoped.base newc) = Scoped.base oldc /\
            Scoped.scope newc = Scoped.scope oldc /\
            forall name,
              visible Σ renamed (Scoped.scope newc, own_name (Scoped.base oldc) name) =
              visible Σ original (Scoped.scope oldc, name)
        | None, None => True
        | _, _ => False
        end.

      Theorem rekey_candidate_keeps_scope_and_priority original renamed name id :
        rekey_visible_providers original renamed ->
        Scoped.candidate name_eq Σ rekey_table renamed (PublicName name) id =
        Scoped.candidate N_eq_dec Σ source_table original name id.
      Proof.
        intros [_ Related]. specialize (Related id).
        unfold Scoped.candidate.
        destruct (fibers Σ original id), (fibers Σ renamed id);
          try contradiction; [|reflexivity].
        destruct Related as (Origin & Scope & Bindings).
        cbn [rekey_table Scoped.xexports Scoped.xprio].
        rewrite rekey_exports_keep_membership, Origin.
        destruct (has_export (Scoped.base (comp Σ f)) name) eqn:Export; [|reflexivity].
        specialize (Bindings name).
        rewrite exported_own_name in Bindings by now apply name_membership.
        now rewrite Bindings, Scope.
      Qed.

      Theorem rekey_candidates_keep_selection original renamed name :
        rekey_visible_providers original renamed ->
        Scoped.candidates name_eq Σ rekey_table renamed (PublicName name) =
          Scoped.candidates N_eq_dec Σ source_table original name /\
        Scoped.select name_eq Σ rekey_table renamed (PublicName name) =
          Scoped.select N_eq_dec Σ source_table original name /\
        Scoped.tied name_eq Σ rekey_table renamed (PublicName name) =
          Scoped.tied N_eq_dec Σ source_table original name.
      Proof.
        intro Related.
        assert (Candidates :
          Scoped.candidates name_eq Σ rekey_table renamed (PublicName name) =
            Scoped.candidates N_eq_dec Σ source_table original name).
        { unfold Scoped.candidates, names. rewrite (proj1 Related).
          induction (seq 0 (next Σ original)) as [|id rest IH]; [reflexivity|].
          cbn [Scoped.omap].
          rewrite (rekey_candidate_keeps_scope_and_priority _ _ name id Related).
          now destruct (Scoped.candidate N_eq_dec Σ source_table original name id); rewrite IH. }
        split; [exact Candidates|]. split; unfold Scoped.select, Scoped.tied; now rewrite Candidates.
      Qed.

      Lemma rekey_globals_are_public a :
        Scoped.globals Σ rekey_table a = map PublicName (Scoped.globals Σ source_table (source a)).
      Proof.
        unfold Scoped.globals. cbn [rekey_table Scoped.xdeps].
        induction (deps (source a)) as [|[name|name] rest IH]; [reflexivity| |];
          cbn [map Scoped.omap rekey_dependency]; now rewrite IH.
      Qed.

      Theorem rekey_choice_keeps_global_selection original renamed a :
        rekey_visible_providers original renamed ->
        Scoped.choose name_eq Σ rekey_table renamed a =
        rekey_selection (Scoped.choose N_eq_dec Σ source_table original (source a)).
      Proof.
        intro Related. unfold Scoped.choose, rekey_selection.
        rewrite rekey_globals_are_public, !map_map. apply map_ext. intro name.
        cbn. now rewrite (proj1 (proj2 (rekey_candidates_keep_selection _ _ name Related))).
      Qed.

      Lemma rekey_inherit_keeps_global_selection a
          (original : @Scoped.XC N C) (renamed : @Scoped.XC Name Clone) :
        Scoped.sel renamed = rekey_selection (Scoped.sel original) ->
        Scoped.inherit name_eq Σ rekey_table renamed a =
        rekey_selection (Scoped.inherit N_eq_dec Σ source_table original (source a)).
      Proof.
        intro Selection. unfold Scoped.inherit, rekey_selection.
        rewrite rekey_globals_are_public, !map_map. apply map_ext. intro name.
        unfold Scoped.assoc_or. now rewrite Selection, rekey_selection_keeps_global_lookup.
      Qed.

      (** The actual child constructor extends the lexical environment with
          one scope and inherits the remapped global selection. The caller
          supplies the same source child and a related parent context. *)
      Theorem rekey_child_keeps_scope_and_environments a segment frames
          (original : @Scoped.XC N C) (renamed : @Scoped.XC Name Clone) :
        source (Scoped.base renamed) = Scoped.base original ->
        Scoped.scope renamed = Scoped.scope original ->
        Scoped.env original = source_environment frames ->
        Scoped.env renamed = rekey_environment frames ->
        Scoped.sel renamed = rekey_selection (Scoped.sel original) ->
        let old := Scoped.child N_eq_dec Σ source_table original segment (source a) in
        let new := Scoped.child name_eq Σ rekey_table renamed segment a in
        Scoped.scope new = Scoped.scope old /\
        Scoped.env old = source_environment ((Scoped.base original, Scoped.scope original) :: frames) /\
        Scoped.env new = rekey_environment ((Scoped.base original, Scoped.scope original) :: frames) /\
        Scoped.sel new = rekey_selection (Scoped.sel old).
      Proof.
        intros Base Scope OldEnv NewEnv Selection. cbn [Scoped.child Scoped.scope Scoped.env Scoped.sel].
        split; [now rewrite Scope|]. split.
        - unfold Scoped.child_env. now rewrite OldEnv.
        - split.
          + unfold Scoped.child_env. cbn [rekey_table Scoped.xprivs].
            now rewrite NewEnv, map_map, Base, Scope.
          + now apply rekey_inherit_keeps_global_selection.
      Qed.

      (** A ready provision of an exported source name writes the exact
          public key at its existing scope. This is one real [LStep],
          with one allocation and an unchanged binding at every other key. *)
      Theorem rekeyed_export_provision_writes_one_binding
          (s : RenamedState) id f name store rest spawn_index acc w :
        fibers Σ s id = Some f ->
        let x := comp Σ f in let a := Scoped.base x in
        let key := (Scoped.scope x, PublicName name) in
        In name (exports (source a)) ->
        life Σ f = Loading Σ
          (Scoped.lift name_eq Σ rekey_table x spawn_index
            (rekey_program a (PProvide name store rest))) acc w ->
        Scoped.fresh name_eq Σ rekey_table s f = true ->
        binds Σ s key = None ->
        exists after,
          Scoped.kstep name_eq Σ rekey_table s (LStep id) = Some after /\
          next Σ after = S (next Σ s) /\
          binds Σ after key = Some (mkBinding Σ (next Σ s) id store) /\
          (forall other, other <> key -> binds Σ after other = binds Σ s other).
      Proof.
        intros Found x a key Export Loading Fresh Empty.
        cbn [rekey_program Scoped.lift] in Loading.
        fold a in Loading. rewrite (exported_own_name _ _ Export) in Loading.
        fold key in Loading.
        assert (Declared : kmem (Scoped.key_eq_dec name_eq)
          key (provs Σ (Scoped.prog' name_eq Σ rekey_table x)) = true).
        { unfold kmem. apply existsb_exists. exists key. split.
          - unfold key. cbn [Scoped.prog' provs]. apply in_map.
            unfold Scoped.xprovs. apply in_or_app. right.
            cbn [rekey_table Scoped.xexports]. now apply in_map.
          - unfold keqb. now destruct (Scoped.key_eq_dec name_eq key key). }
        unfold Scoped.kstep, Calculus.step. rewrite Found, Fresh, Loading.
        cbn [may_step load_step]. fold x. rewrite Declared, Empty.
        eexists. split; [reflexivity|].
        cbn [set_life set_fiber with_fibers bump log_ini with_binds next binds].
        split; [reflexivity|]. unfold bupd, keqb.
        split.
        - now destruct (Scoped.key_eq_dec name_eq key key).
        - intros other Different. now destruct (Scoped.key_eq_dec name_eq other key).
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

    Lemma rekey_table_provisions_are_own_names a :
      Scoped.xprovs Σ rekey_table a =
      map (own_name (source a)) (Scoped.xprovs Σ source_table (source a)).
    Proof.
      unfold Scoped.xprovs. cbn [rekey_table Scoped.xprivs Scoped.xexports].
      rewrite map_app. f_equal. apply map_ext_in. intros name Export.
      symmetry. now apply exported_own_name.
    Qed.

    Lemma rekey_program_preserves_all_done_provision a name program :
      AllDoneProv Σ name program ->
      AllDoneProv Σ (own_name (source a) name) (rekey_program a program).
    Proof. induction 1; cbn [rekey_program]; constructor; auto. Qed.

    Theorem rekey_table_preserves_total_provision :
      (forall c name, In name (Scoped.xprovs Σ source_table c) ->
        AllDoneProv Σ name (Scoped.xbody Σ (source_table c))) ->
      forall a key, In key (Scoped.xprovs Σ rekey_table a) ->
        AllDoneProv Σ key (Scoped.xbody Σ (rekey_table a)).
    Proof.
      intros Total a key Provided. rewrite rekey_table_provisions_are_own_names in Provided.
      apply in_map_iff in Provided as (name & <- & Here).
      cbn [rekey_table Scoped.xbody]. now apply rekey_program_preserves_all_done_provision, Total.
    Qed.

    Lemma rekey_public_use_has_source_edge a dep name :
      In dep (deps (source a)) ->
      Scoped.dname (rekey_dependency (ancestry a) dep) = PublicName name ->
      uses_public_name roots (source a) name.
    Proof.
      intros InDeps Name. destruct dep as [local|global].
      - cbn [rekey_dependency Scoped.dname] in Name. unfold local_name in Name.
        destruct (nearest_private local (ancestry a)) as [provider|] eqn:Nearest; [|discriminate].
        pose proof (nearest_private_declares_name _ _ _ Nearest) as [_ Declares].
        apply name_membership in Declares. unfold own_name in Name.
        destruct (has_export provider local) eqn:Export;
          [|rewrite Declares in Name; discriminate].
        injection Name as ->. right. split; [exact InDeps|].
        exists (ancestry a), provider. split; [apply valid_contexts|].
        split; [exact Nearest|now apply name_membership].
      - injection Name as ->. now left.
    Qed.

    Lemma rekey_private_use_has_ancestor a dep provider name :
      Scoped.dname (rekey_dependency (ancestry a) dep) = PrivateName provider name ->
      In provider (ancestry a).
    Proof.
      destruct dep as [local|global]; [|discriminate].
      cbn [rekey_dependency Scoped.dname]. unfold local_name.
      destruct (nearest_private local (ancestry a)) as [owner|] eqn:Nearest; [|discriminate].
      unfold own_name. destruct (has_export owner local), (has_private owner local); try discriminate.
      injection 1 as <- _. exact (proj1 (nearest_private_declares_name _ _ _ Nearest)).
    Qed.

    Theorem contextual_rank_recovers_kabove a b :
      ScopedTerm.KAbove Σ rekey_table a b -> rank (source a) < rank (source b).
    Proof.
      intros [(key & Provided & Required)|Spawn].
      - rewrite rekey_table_provisions_are_own_names in Provided.
        apply in_map_iff in Provided as (name & <- & Provision).
        cbn [rekey_table Scoped.xdeps] in Required. rewrite map_map in Required.
        apply in_map_iff in Required as (dep & Match & Requirement).
        unfold own_name in Match.
        destruct (has_export (source a) name) eqn:Export.
        + apply increases. right. exists name. split; [now apply name_membership|].
          eapply rekey_public_use_has_source_edge; eassumption.
        + assert (Private : has_private (source a) name = true).
          { unfold Scoped.xprovs in Provision. apply in_app_iff in Provision as [Private|Public].
            - now apply name_membership.
            - apply name_membership in Public. congruence. }
          rewrite Private in Match.
          eapply ancestor_rank; [apply valid_contexts|exact (rekey_private_use_has_ancestor b dep (source a) name Match)].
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
Print Assumptions rekeyed_exported_ancestor_is_the_local_key.
Print Assumptions rekey_program_keeps_bound.
Print Assumptions rekey_program_preserves_source_spawns.
Print Assumptions rekey_operation_keeps_scope.
Print Assumptions rekey_table_provisions_are_own_names.
Print Assumptions rekey_table_preserves_total_provision.
Print Assumptions rekey_candidate_keeps_scope_and_priority.
Print Assumptions rekey_candidates_keep_selection.
Print Assumptions rekey_choice_keeps_global_selection.
Print Assumptions rekey_child_keeps_scope_and_environments.
Print Assumptions rekeyed_export_provision_writes_one_binding.
Print Assumptions contextual_rank_recovers_kabove.

Print Assumptions contextual_clones_terminate.
