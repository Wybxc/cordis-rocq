(** Research profile for invocation scopes on the actual Intersect machine.

    Admission executes an inseparable IReact/LBegin pair. The parent must be
    Active with its current target, and the new scope's captured bindings
    must be inherited from the parent's committed view. This profile admits
    only calls whose owner is the reaction parent. The ordinary Intersect
    step stores the real child and captured view.

    A retirement hold keeps the owner from undoing effects or forcing child
    retirement until the admitted scope is physically removed. Confirmation
    and guarded expiry both project to ODispose of the admitted child.
    Until either settlement, the child keeps its captured view even when
    its target changes. A native body failure can start that child's own
    retirement. Modeling host computation remains a separate obligation. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Service Calculus Preservation Recovery Runtime Termination.
From Cordis Require Import Ext.Intersect Ext.IntersectLive.
Import ListNotations.

Section Invocation.
  Context {K : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) {C E : Type} (program : C -> @IComponent K S C E).

  Local Notation State := (@State K S C).
  Local Notation IStep := (istep keq S program).
  Local Notation IRun := (irun keq S program).
  Local Notation Table := (progE S program None).

  Definition inherited (owner_view scope_view : @View K) : bool :=
    forallb (fun kp =>
      match lookup_view keq (fst kp) owner_view with
      | Some generation => Nat.eqb generation (snd kp)
      | None => false
      end) scope_view.

  Definition atomic_react_begin (before : State) owner slot event : option State :=
    match fibers S before owner with
    | Some parent =>
        match life S parent with
        | Active _ _ view =>
            if target_is keq S Table before owner view then
              match IStep before (@IReact C E owner slot event) with
              | Some staged =>
                  match IStep staged (ICore (LBegin (next S before))) with
                  | Some begun =>
                      match fibers S begun (next S before) with
                      | Some child =>
                          if inherited view (view_of S (life S child))
                          then Some begun else None
                      | None => None
                      end
                  | None => None
                  end
              | None => None
              end
            else None
        | _ => None
        end
    | None => None
    end.

  Theorem atomic_admission_projects_and_inherits before owner slot event after :
    atomic_react_begin before owner slot event = Some after ->
    IRun before [IReact owner slot event; ICore (LBegin (next S before))] = Some after /\
    exists parent acc owner_view child,
      fibers S before owner = Some parent /\
      life S parent = Active S acc owner_view /\
      target_is keq S Table before owner owner_view = true /\
      fibers S after (next S before) = Some child /\
      inherited owner_view (view_of S (life S child)) = true.
  Proof.
    unfold atomic_react_begin.
    destruct (fibers S before owner) as [parent|] eqn:Hparent; [|discriminate].
    destruct (life S parent) as [| |acc view|] eqn:Hlife; try discriminate.
    destruct (target_is keq S Table before owner view) eqn:Hcurrent; [|discriminate].
    destruct (IStep before (IReact owner slot event)) as [staged|] eqn:Hreact;
      [|discriminate].
    destruct (IStep staged (ICore (LBegin (next S before)))) as [begun|] eqn:Hbegin;
      [|discriminate].
    destruct (fibers S begun (next S before)) as [child|] eqn:Hchild; [|discriminate].
    destruct (inherited view (view_of S (life S child))) eqn:Hview; [|discriminate].
    intros [= <-]. split.
    - cbn [irun]. now rewrite Hreact, Hbegin.
    - exists parent, acc, view, child. now repeat split.
  Qed.

  Lemma begin_installs_target before scope f after :
    fibers S before scope = Some f ->
    IStep before (ICore (LBegin scope)) = Some after ->
    exists view, target S Table before scope = Some view /\
      fibers S after scope = Some
        (mkFiber S (Calculus.comp S f) (parent S f) (disposed S f)
          (Loading S (body S (Table (Calculus.comp S f))) [] view)).
  Proof.
    intros Hfiber. cbn [istep Calculus.step]. rewrite Hfiber.
    destruct (life S f) as [z| | |]; try discriminate.
    destruct z; try discriminate.
    destruct (target S Table before scope) as [view|]; [|discriminate].
    intros [= <-]. exists view. split; [reflexivity|].
    unfold set_life, set_fiber, with_fibers, fupd. cbn [fibers].
    now rewrite Nat.eqb_refl.
  Qed.

  (** The admitted fiber is the actual fresh reaction child, with its real
      Core Loading snapshot and the owner as its physical parent. *)
  Theorem atomic_admission_starts_fresh_child before owner slot event after :
    WF keq S Table before ->
    atomic_react_begin before owner slot event = Some after ->
    fibers S before (next S before) = None /\
    exists selected captured,
      fibers S after (next S before) =
        Some (mkFiber S selected (Some owner) false
                (Loading S (body S (Table selected)) [] captured)).
  Proof.
    intros W Hadmit. split; [exact (fresh_none keq S Table before W)|].
    destruct (atomic_admission_projects_and_inherits before owner slot event after Hadmit) as [Hword _].
    cbn [irun] in Hword.
    destruct (IStep before (IReact owner slot event)) as [staged|] eqn:Hreact;
      [|discriminate].
    cbn [istep] in Hreact.
    pose proof (Runtime.react_shape keq S (progE S program (Some event))
                  before staged owner slot Hreact)
      as (f & acc & w & selected & Hfiber & _ & _ & _ & ->).
    assert (Hdistinct : Nat.eqb (next S before) owner = false).
    { apply Nat.eqb_neq. pose proof (wf_names keq S Table before W owner f Hfiber). lia. }
    assert (Hnew : fibers S
       (set_life S (bump S (with_fibers S before
         (fupd S (fibers S before) (next S before)
           (Some (mkFiber S selected (Some owner) false (Inactive S None))))))
         owner f (Active S (USpawn S (next S before) :: acc) w)) (next S before) =
       Some (mkFiber S selected (Some owner) false (Inactive S None))).
    { unfold set_life, set_fiber, with_fibers, fupd.
      cbn [fibers bump]. now rewrite Hdistinct, Nat.eqb_refl. }
    destruct (IStep _ (ICore (LBegin (next S before)))) as [begun|] eqn:Hbegin in Hword;
      [|discriminate].
    injection Hword as <-.
    destruct (begin_installs_target _ _ _ _ Hnew Hbegin) as (captured & _ & Hend).
    now exists selected, captured.
  Qed.

  Record InvocationState := InvState {
    underlying : State;
    admitted : list (nat * nat);
    confirmed : list nat;
    expired : list nat
  }.

  Definition initial := InvState (@init K S C) [] [] [].

  Definition live_scope (s : InvocationState) owner : bool :=
    existsb (fun row =>
      Nat.eqb owner (fst row) &&
      match fibers S (underlying s) (snd row) with
      | Some _ => true
      | None => false
      end) (admitted s).

  Definition retiring_actor (label : @Label C) : option nat :=
    match label with
    | LUndo n | LRetireChild n | LUnloaded n | LRemove n => Some n
    | _ => None
    end.

  Definition pending_scope (s : InvocationState) scope : bool :=
    match fibers S (underlying s) scope with
    | Some f => negb (disposed S f) &&
        existsb (fun row => Nat.eqb scope (snd row)) (admitted s)
    | None => false
    end.

  Definition may_revoke_view (label : @Label C) : option nat :=
    match label with
    | ODispose n | ORestart n | LDivert n | LLeave n => Some n
    | _ => retiring_actor label
    end.

  Definition core_allowed s label : bool :=
    (match may_revoke_view label with Some n => negb (pending_scope s n) | None => true end) &&
    (match retiring_actor label with Some n => negb (live_scope s n) | None => true end).

  Inductive InvocationLabel :=
  | Core (label : @Label C)
  | Admit (owner handler : nat) (event : E)
  | Confirm (scope : nat)
  | Expire (scope : nat).

  Inductive Outcome := HostConfirmed | ForcedExpired.

  Definition outcome_ids (s : InvocationState) := confirmed s ++ expired s.
  Definition logged (s : InvocationState) scope := existsb (Nat.eqb scope) (outcome_ids s).

  Definition closing (γ : State) actor :=
    match fibers S γ actor with
    | None => false
    | Some f => disposed S f ||
        match life S f with Unloading _ _ _ _ => true | _ => false end
    end.

  Definition captured_provider_closing (γ : State) (entry : K * nat) :=
    match binds S γ (fst entry) with
    | None => false
    | Some b => Nat.eqb (pid S b) (snd entry) && closing γ (Calculus.owner S b)
    end.

  (** Expiry is a retirement policy. A restart can hide a pinned provider
      while its disposal flag is still false. *)
  Definition captured_endpoint_closing (γ : State) child :=
    match fibers S γ child with
    | None => false
    | Some f =>
        (match parent S f with Some owner => closing γ owner | None => false end) ||
        existsb (captured_provider_closing γ) (view_of S (life S f))
    end.

  Definition blocks_retirement (s : InvocationState) child :=
    closing (underlying s) child || captured_endpoint_closing (underlying s) child.

  Definition admit_scope s owner handler event : option InvocationState :=
    let child := next S (underlying s) in
    match atomic_react_begin (underlying s) owner handler event with
    | Some begun =>
        if captured_endpoint_closing begun child then None
        else Some (InvState begun ((owner, child) :: admitted s) (confirmed s) (expired s))
    | None => None
    end.

  Definition core_transition s label : option InvocationState :=
    option_map (fun after => InvState after (admitted s) (confirmed s) (expired s))
      (IStep (underlying s) (ICore label)).

  Definition record_outcome (s : InvocationState) scope outcome :=
    match outcome with
    | HostConfirmed => InvState (underlying s) (admitted s) (scope :: confirmed s) (expired s)
    | ForcedExpired => InvState (underlying s) (admitted s) (confirmed s) (scope :: expired s)
    end.

  Definition settle_scope s scope outcome :=
    if pending_scope s scope && negb (logged s scope) then
      option_map (fun mid => record_outcome mid scope outcome) (core_transition s (ODispose scope))
    else None.

  Definition invocation_step (s : InvocationState) (l : InvocationLabel)
      : option InvocationState :=
    match l with
    | Core label =>
        if core_allowed s label then core_transition s label else None
    | Admit owner handler event => admit_scope s owner handler event
    | Confirm child => settle_scope s child HostConfirmed
    | Expire child =>
        if blocks_retirement s child then settle_scope s child ForcedExpired else None
    end.

  Fixpoint invocation_run (s : InvocationState) (ls : list InvocationLabel)
      : option InvocationState :=
    match ls with
    | [] => Some s
    | l :: rest =>
        match invocation_step s l with
        | Some mid => invocation_run mid rest
        | None => None
        end
    end.

  Lemma admit_scope_checks_open_endpoints s owner handler event after :
    admit_scope s owner handler event = Some after ->
    let child := next S (underlying s) in
    exists begun,
      atomic_react_begin (underlying s) owner handler event = Some begun /\
      captured_endpoint_closing begun child = false /\
      after = InvState begun ((owner, child) :: admitted s) (confirmed s) (expired s).
  Proof.
    unfold admit_scope.
    destruct (atomic_react_begin (underlying s) owner handler event) as [begun|] eqn:Begin;
      [|discriminate].
    destruct (captured_endpoint_closing begun (next S (underlying s))) eqn:Open;
      [discriminate|].
    intros [= <-]. now exists begun.
  Qed.

  Lemma core_transition_projects s l after :
    core_transition s l = Some after ->
    IStep (underlying s) (ICore l) = Some (underlying after).
  Proof.
    unfold core_transition.
    destruct (IStep (underlying s) (ICore l)); cbn; [intros [= <-]; reflexivity|discriminate].
  Qed.

  Lemma settle_scope_projects s child outcome after :
    settle_scope s child outcome = Some after ->
    IStep (underlying s) (ICore (ODispose child)) = Some (underlying after).
  Proof.
    unfold settle_scope. destruct (pending_scope s child && negb (logged s child)); [|discriminate].
    destruct (core_transition s (ODispose child)) as [mid|] eqn:Projection; cbn; [|discriminate].
    intros [= <-]. destruct outcome; now apply core_transition_projects in Projection.
  Qed.

  Lemma core_projects s l after :
    invocation_step s (Core l) = Some after ->
    IStep (underlying s) (ICore l) = Some (underlying after).
  Proof.
    cbn [invocation_step]. destruct (core_allowed s l); [|discriminate].
    apply core_transition_projects.
  Qed.

  Lemma step_projects s l after :
    invocation_step s l = Some after ->
    exists word, IRun (underlying s) word = Some (underlying after).
  Proof.
    destruct l as [l|owner handler event|child|child]; intro H.
    - exists [ICore l]. cbn [irun]. now rewrite (core_projects s l after H).
    - cbn [invocation_step] in H.
      destruct (admit_scope_checks_open_endpoints _ _ _ _ _ H) as (γ & Ha & _ & ->).
      apply atomic_admission_projects_and_inherits in Ha as [Hword _].
      exists [IReact owner handler event; ICore (LBegin (next S (underlying s)))].
      exact Hword.
    - exists [ICore (ODispose child)]. cbn [irun].
      now rewrite (settle_scope_projects s child HostConfirmed after H).
    - cbn [invocation_step] in H. destruct (blocks_retirement s child); [|discriminate].
      exists [ICore (ODispose child)]. cbn [irun].
      now rewrite (settle_scope_projects s child ForcedExpired after H).
  Qed.

  Lemma irun_cat s prefix suffix :
    IRun s (prefix ++ suffix) =
    match IRun s prefix with Some mid => IRun mid suffix | None => None end.
  Proof.
    revert s. induction prefix as [|label rest IH]; intro s; cbn; [reflexivity|].
    destruct (IStep s label); [apply IH|reflexivity].
  Qed.

  Theorem invocation_run_projects s ls after :
    invocation_run s ls = Some after ->
    exists word, IRun (underlying s) word = Some (underlying after).
  Proof.
    revert s. induction ls as [|label rest IH]; intros s H.
    - cbn in H. injection H as <-. now exists [].
    - cbn in H. destruct (invocation_step s label) as [mid|] eqn:Hstep;
        [|discriminate].
      destruct (step_projects s label mid Hstep) as [prefix Hprefix].
      destruct (IH mid H) as [suffix Hsuffix].
      exists (prefix ++ suffix). now rewrite irun_cat, Hprefix.
  Qed.

  Lemma projected_shadow s word after observation gone :
    IRun s word = Some after ->
    exists replayed, ishadow_run keq S program gone s word observation = Some (after, replayed).
  Proof.
    revert s observation. induction word as [|label rest IH]; intros s observation H.
    - cbn in H. injection H as <-. now exists observation.
    - cbn in H |- *. destruct (IStep s label) as [mid|] eqn:Hs; [|discriminate].
      now apply IH.
  Qed.

  (** Recovery comes from the unchanged Intersect recovery theorem on
      the exact expanded execution, rather than a new host predicate. *)
  Theorem invocation_run_effect_exact s ls after n :
    (forall a t, WellBehaved (Σ := S) a t) ->
    (forall k a b ta tb, CoPair S Table k a b -> ta <> tb ->
       RevertIndep (Σ := S) a ta b tb) ->
    WF keq S Table (underlying s) -> Prov S Table (underlying s) ->
    fibers S (underlying s) n = None ->
    invocation_run s ls = Some after ->
    (match fibers S (underlying after) n with
     | Some f => is_installed S (life S f) = false | None => True
     end) ->
    exists observation,
      forall k,
        match binds S (underlying after) k, observation k with
        | Some b, Some v => bst S b ≃ v
        | None, None => True
        | _, _ => False
        end.
  Proof.
    intros Hwb Hind W P Hnone Hrun Hinactive.
    destruct (invocation_run_projects s ls after Hrun) as [word Hword].
    destruct (projected_shadow _ _ _ (store S (underlying s)) n Hword) as [obs Hobs].
    exists obs. exact
      (ieffect_exact keq S program Hwb Hind n _ word _ obs W P Hnone Hobs Hinactive).
  Qed.

  Section Termination.
    Context (ceq : forall a b : C, {a = b} + {a <> b}).
    Context (budget : nat) (rank : C -> nat) (bound : nat).
    Hypothesis bounded : forall c, Bounded S budget (ibody S (program c)).
    Hypothesis ranked : forall c c', IAbove S program c c' -> rank c < rank c'.
    Hypothesis rank_bounded : forall c, rank c <= bound.

    Definition InvocationLifecycle (after before : InvocationState) : Prop :=
      IInv keq S program budget (underlying before) /\
      exists n label, In label (@lifecycle_labels C n) /\
        invocation_step before (Core label) = Some after.

    Lemma invocation_lifecycle_projects before after :
      InvocationLifecycle after before ->
      ILStepRel keq S program budget (underlying after) (underlying before).
    Proof.
      intros [I (n & label & Hlabel & Hstep)]. split; [exact I|].
      exists n, label. split; [exact Hlabel|].
      now apply (core_projects before label after Hstep).
    Qed.

    Lemma lift_accessibility γ :
      Acc (ILStepRel keq S program budget) γ ->
      forall s, underlying s = γ -> Acc InvocationLifecycle s.
    Proof.
      intros H. induction H as [γ H IH]. intros s <-.
      constructor. intros after Hstep.
      apply (IH (underlying after)).
      - now apply invocation_lifecycle_projects.
      - reflexivity.
    Qed.

    (** This is lifecycle termination after external admissions and
        disposal inputs stop. It does not force the host to complete. *)
    Theorem invocation_lifecycle_terminates ls after :
      invocation_run initial ls = Some after -> Acc InvocationLifecycle after.
    Proof.
      intro H. destruct (invocation_run_projects initial ls after H) as [word Hword].
      assert (reachable : IReachable keq S program (underlying after)).
      { now exists word. }
      apply (lift_accessibility (underlying after)); [|reflexivity].
      exact (itermination_reachable keq S ceq program budget bounded rank bound
               ranked rank_bounded (underlying after) reachable).
    Qed.
  End Termination.
End Invocation.

Print Assumptions atomic_admission_projects_and_inherits.
Print Assumptions atomic_admission_starts_fresh_child.
Print Assumptions admit_scope_checks_open_endpoints.
Print Assumptions invocation_run_projects.
Print Assumptions invocation_run_effect_exact.
Print Assumptions invocation_lifecycle_terminates.
