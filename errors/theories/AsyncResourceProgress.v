(** Quiet native lifecycle with autonomous acquisition reservations.

    Host completion and compensation receipts are outside this scheduler.
    A quiet attached request has a current Loading actor. A stale blocker
    of native cleanup can still divert, even with a pending reservation. *)
From Stdlib Require Import List Bool PeanoNat Lia Wf_nat.
From Cordis Require Import Prelude Service Calculus Ordering Preservation Recovery Progress.
From CordisErr Require Import Resource AsyncResourceReservation AsyncResourceTermination.
Import ListNotations.

Section Progress.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).
  Local Notation Managed := (@Managed K C S).
  Local Notation Step := (AsyncResourceReservation.next keq S program is_acq).
  Local Notation NativeStep := (Calculus.step keq S program).
  Local Notation Core s := (rcore S (native S s)).

  Definition managed_reachable (s : Managed) : Prop :=
    exists history, run keq S program is_acq (initial S) history = Some s.

  Definition managed_quiet (s : Managed) : Prop :=
    forall label, autonomous_label label -> Step s label = None.

  Definition waiting_for_host (s : Managed) n (f : @Fiber K S C) : Prop :=
    exists P acc view id r,
      life S f = Loading S P acc view /\ target_is keq S program (Core s) n view = true /\
      nth_error (requests S s) id = Some r /\ status r = Pending /\ requester r = n.

  Lemma reachable_progress_invariants s : managed_reachable s ->
    WF keq S program (Core s) /\ Inv2 S program (Core s).
  Proof.
    intros [history Accepted].
    pose proof (run_projects keq S program is_acq history (initial S) s Accepted) as Projected.
    pose proof (rrun_core keq S program is_acq _ _ _ Projected) as Native.
    cbn [initial native rinit rcore] in Native.
    assert (Keep : forall word before after,
      WF keq S program before -> Prov S program before -> Inv2 S program before ->
      run_labels keq S program before word = Some after ->
      WF keq S program after /\ Inv2 S program after).
    { induction word as [|label rest IH]; intros before after WF0 Prov0 Inv0 Run;
        cbn [run_labels] in Run.
      - now injection Run as <-.
      - destruct (NativeStep before label) as [middle|] eqn:Move; [|discriminate].
        eapply IH; [| | |exact Run].
        + eapply preservation; eassumption.
        + eapply prov_step; eassumption.
        + eapply inv2_step; eassumption. }
    eapply Keep; [apply wf_init | apply prov_init | apply inv2_init | exact Native].
  Qed.

  Lemma quiet_native_when_allowed s n label :
    managed_quiet s -> In label (@lifecycle_labels C n) ->
    core_allowed keq S program is_acq s (RCore label) = true ->
    NativeStep (Core s) label = None.
  Proof.
    intros Quiet Kind Allowed.
    pose proof (Quiet (Native (RCore label)) (autonomous_core n label Kind)) as Blocked.
    cbn [AsyncResourceReservation.next] in Blocked. rewrite Allowed in Blocked.
    destruct (NativeStep (Core s) label) eqn:Move; [|reflexivity].
    assert (Lands : exists after,
      rstep keq S program is_acq (native S s) (RCore label) = Some after).
    { destruct label; cbn [Resource.rstep]; rewrite Move; eexists; reflexivity. }
    destruct Lands as (after & Landed). rewrite Landed in Blocked. discriminate.
  Qed.

  Lemma quiet_loading_waits s n f P acc view :
    managed_quiet s -> fibers S (Core s) n = Some f ->
    life S f = Loading S P acc view -> waiting_for_host s n f.
  Proof.
    intros Quiet At LoadingAt.
    assert (Current : target_is keq S program (Core s) n view = true).
    { pose proof (quiet_native_when_allowed s n (LDivert n) Quiet ltac:(cbn; tauto) eq_refl) as Divert.
      cbn [Calculus.step] in Divert. rewrite At, LoadingAt in Divert.
      destruct (target_is keq S program (Core s) n view); congruence. }
    assert (Exists : existsb (pending_at n) (requests S s) = true).
    { destruct (existsb (pending_at n) (requests S s)) eqn:PendingFor; [reflexivity|].
      exfalso. destruct (successful_acquisition_at keq S program is_acq (Core s) n) eqn:Acq.
      - pose proof (Quiet (Reserve n) (autonomous_reserve n)) as Blocked.
        cbn [AsyncResourceReservation.next] in Blocked. rewrite PendingFor in Blocked.
        unfold successful_acquisition_at in Acq.
        destruct (acquisition_at keq S program is_acq (Core s) n) as [[[k op] binding]|] eqn:Resolved;
          [|discriminate].
        unfold reserve_at in Blocked. now rewrite At, LoadingAt, Current, Resolved in Blocked.
      - assert (Allowed : core_allowed keq S program is_acq s (RCore (LStep n)) = true).
        { unfold core_allowed. now rewrite PendingFor, Acq. }
        pose proof (quiet_native_when_allowed s n (LStep n) Quiet ltac:(cbn; tauto) Allowed) as Stuck.
        cbn [Calculus.step] in Stuck. rewrite At, LoadingAt in Stuck.
        destruct P; cbn [may_step] in Stuck; try rewrite Current in Stuck; discriminate. }
    apply existsb_exists in Exists as (r & Member & SameActor).
    apply In_nth_error in Member as (id & Slot).
    unfold pending_at in SameActor.
    destruct (status r) eqn:PendingState; try discriminate.
    apply Nat.eqb_eq in SameActor.
    exists P, acc, view, id, r. repeat split; congruence.
  Qed.

  Context (above_wf : well_founded (fun dependent provider => Above S program provider dependent)).

  Theorem managed_quiet_settled s :
    managed_reachable s -> managed_quiet s ->
    forall n f, fibers S (Core s) n = Some f ->
      settled_fiber S program (Core s) n f \/ waiting_for_host s n f.
  Proof.
    intros Reach Quiet.
    destruct (reachable_progress_invariants s Reach) as [W [Unique Spawns]].
    set (gamma := Core s).
    fold gamma in W, Unique, Spawns.
    assert (NativeQuiet : forall n l, In l (@lifecycle_labels C n) ->
      core_allowed keq S program is_acq s (RCore l) = true ->
      NativeStep gamma l = None)
      by exact (fun n label => quiet_native_when_allowed s n label Quiet).
    assert (NoLeave : forall n f acc view, fibers S gamma n = Some f ->
      life S f = Active S acc view -> target S program gamma n = Some view).
    { intros n f acc view At Life.
      pose proof (NativeQuiet n (LLeave n) ltac:(cbn; tauto) eq_refl) as Refused.
      cbn [Calculus.step] in Refused. rewrite At, Life in Refused.
      destruct (target_is keq S program gamma n view) eqn:Current; [|discriminate].
      now apply (target_is_spec keq S program) in Current. }
    assert (NoRemove : forall n f, fibers S gamma n = Some f ->
      is_installed S (life S f) = false -> disposed S f = false).
    { intros n f At Inactive. destruct (disposed S f) eqn:Disposed; [|reflexivity].
      pose proof (has_child_inactive keq S program gamma n f W At Inactive) as NoChild.
      pose proof (NativeQuiet n (LRemove n) ltac:(cbn; tauto) eq_refl) as Refused.
      destruct (life S f) as [err| | |] eqn:Life; try discriminate.
      cbn [Calculus.step] in Refused. now rewrite At, Life, Disposed, NoChild in Refused. }
    assert (NoUnloading : forall c n f, fibers S gamma n = Some f ->
      Calculus.comp S f = c -> forall acc view failure, life S f <> Unloading S acc view failure).
    { intros c. induction (above_wf c) as [c _ IH].
      intros n f At Component acc view failure Life.
      destruct acc as [|u acc].
      { pose proof (NativeQuiet n (LUnloaded n) ltac:(cbn; tauto) eq_refl) as Refused.
        cbn [Calculus.step] in Refused. now rewrite At, Life in Refused. }
      assert (Blocked : forall m g, fibers S gamma m = Some g ->
        Above S program c (Calculus.comp S g) ->
        target S program gamma m = None -> is_installed S (life S g) = true -> False).
      { intros m g Child Above Target Installed.
        destruct (life S g) as [err|P a v|a v|a v err] eqn:ChildLife.
        - discriminate.
        - destruct (quiet_loading_waits s m g P a v Quiet Child ChildLife)
            as (P' & a' & v' & id & r & _ & Current & _).
          unfold target_is in Current. fold gamma in Current. now rewrite Target in Current.
        - pose proof (NoLeave _ _ _ _ Child ChildLife). congruence.
        - exact (IH _ Above m g Child eq_refl a v err ChildLife). }
      assert (NoRelied : forall k p, In (UProv S k p) (u :: acc) ->
        relied S gamma n p = true -> False).
      { intros k p InAcc Held.
        unfold relied in Held. apply existsb_exists in Held as (m & _ & Found).
        apply andb_true_iff in Found as [_ Resolves]. unfold resolves in Resolves.
        destruct (fibers S gamma m) as [g|] eqn:Child; [|discriminate].
        apply andb_true_iff in Resolves as [Installed Captured].
        apply existsb_exists in Captured as ([k' p'] & InView & PID). cbn in PID.
        apply Nat.eqb_eq in PID as ->.
        assert (Undo : In (UProv S k p) (acc_of S (life S f))) by (rewrite Life; exact InAcc).
        destruct (wf_uprov keq S program gamma W n f k p At Undo) as (b & Binding & SamePID & Owner).
        destruct (wf_view keq S program gamma W m g k' p Child InView) as (b' & Binding' & PID' & _).
        assert (k' = k) by (apply (Unique k' k b' b Binding' Binding); congruence).
        subst k'.
        assert (Dependency : In k (deps S (program (Calculus.comp S g)))).
        { pose proof (wf_view_keys keq S program gamma W m g Child Installed) as Keys.
          unfold fdeps in Keys. rewrite <- Keys. apply in_map_iff. exists (k,p); auto. }
        apply (Blocked m g Child); [| |exact Installed].
        - left. exists k. split; [|exact Dependency].
          destruct (wf_bind keq S program gamma W k b Binding) as (provider & AtProvider & _ & Provides & _).
          rewrite Owner, At in AtProvider. injection AtProvider as <-.
          rewrite <- Component. exact (kmem_In keq k _ Provides).
        - apply (target_none S program gamma m g k Child Dependency).
          unfold visible. now rewrite Binding, Owner, At, Life. }
      assert (Unheld : held S gamma n (u :: acc) = false).
      { destruct (held S gamma n (u :: acc)) eqn:Holds; [|reflexivity].
        exfalso. unfold held in Holds. apply existsb_exists in Holds as (reason & InAcc & Holding).
        destruct reason as [|k p|]; try discriminate. exact (NoRelied _ _ InAcc Holding). }
      pose proof (NativeQuiet n (LUndo n) ltac:(cbn; tauto) eq_refl) as UndoNone.
      cbn [Calculus.step] in UndoNone. rewrite At, Life, Unheld in UndoNone.
      destruct u as [k p tok undo|k p|m]; cbn [undo_step] in UndoNone.
      - destruct (binds S gamma k) as [b|]; [destruct (Nat.eqb (pid S b) p)|]; discriminate.
      - destruct (relied S gamma n p) eqn:Relied.
        + exact (NoRelied k p (or_introl eq_refl) Relied).
        + destruct (binds S gamma k) as [b|]; [destruct (Nat.eqb (pid S b) p)|]; discriminate.
      - destruct (fibers S gamma m) as [g|] eqn:Child; [|discriminate].
        pose proof (NativeQuiet n (LRetireChild n) ltac:(cbn; tauto) eq_refl) as RetireNone.
        cbn [Calculus.step] in RetireNone. rewrite At, Life, Child, Unheld in RetireNone.
        destruct (disposed S g) eqn:Disposed; [|discriminate].
        destruct (is_installed S (life S g)) eqn:Installed.
        + apply (Blocked m g Child); [| |exact Installed].
          * right. rewrite <- Component. exact (Spawns n f m g At ltac:(rewrite Life; now left) Child).
          * unfold target. now rewrite Child, Disposed.
        + pose proof (NoRemove m g Child Installed). congruence. }
    intros n f At. fold gamma in At.
    destruct (life S f) as [[err|]|P acc view|acc view|acc view failure] eqn:Life.
    - left. unfold settled_fiber. rewrite Life. apply (NoRemove n f At). now rewrite Life.
    - left. unfold settled_fiber. rewrite Life. split.
      + apply (NoRemove n f At). now rewrite Life.
      + pose proof (NativeQuiet n (LBegin n) ltac:(cbn; tauto) eq_refl) as BeginNone.
        cbn [Calculus.step] in BeginNone. rewrite At, Life in BeginNone.
        destruct (target S program gamma n); congruence.
    - right. exact (quiet_loading_waits s n f P acc view Quiet At Life).
    - left. unfold settled_fiber. rewrite Life. exact (NoLeave n f acc view At Life).
    - exfalso. exact (NoUnloading _ n f At eq_refl acc view failure Life).
  Qed.

  Corollary managed_quiet_without_pending s :
    managed_reachable s -> managed_quiet s ->
    (forall r, In r (requests S s) -> status r <> Pending) ->
    settled S program (Core s).
  Proof.
    intros Reach Quiet NoPending n f At.
    destruct (managed_quiet_settled s Reach Quiet n f At) as
      [Settled|(P & acc & view & id & r & LoadingAt & Current & Slot & PendingState & Actor)].
    - exact Settled.
    - exfalso. apply (NoPending r (nth_error_In _ _ Slot)). exact PendingState.
  Qed.
  Corollary managed_quiet_has_no_disposed_fiber s n f :
    managed_reachable s -> managed_quiet s ->
    fibers S (Core s) n = Some f -> disposed S f = false.
  Proof.
    intros Reach Quiet At.
    destruct (managed_quiet_settled s Reach Quiet n f At) as
      [Settled|(P & acc & view & id & r & LoadingAt & Current & Slot & PendingState & Actor)].
    - unfold settled_fiber in Settled.
      destruct (life S f) as [[err|]|P acc view|acc view|acc view failure]; try contradiction.
      + exact Settled.
      + exact (proj1 Settled).
      + unfold target in Settled. rewrite At in Settled.
        destruct (disposed S f); congruence.
    - unfold target_is, target in Current. rewrite At in Current.
      destruct (disposed S f); congruence.
  Qed.
End Progress.

Section RankedProgress.
  Context {K C : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) (program : C -> @Component K S C) (is_acq : Op S -> bool).

  Corollary ranked_managed_quiet_settled (rank : C -> nat) bound s :
    (forall c d, Above S program c d -> rank c < rank d) ->
    (forall c, rank c <= bound) ->
    managed_reachable keq S program is_acq s -> managed_quiet keq S program is_acq s ->
    forall n f, fibers S (rcore S (native S s)) n = Some f ->
      settled_fiber S program (rcore S (native S s)) n f \/
      waiting_for_host keq S program s n f.
  Proof.
    intros Increases Bounded.
    assert (Ranks : well_founded (fun dependent provider => Above S program provider dependent)).
    { apply (well_founded_lt_compat C (fun c => bound - rank c)).
      intros dependent provider Edge.
      specialize (Increases provider dependent Edge). pose proof (Bounded dependent). lia. }
    exact (managed_quiet_settled keq S program is_acq Ranks s).
  Qed.
End RankedProgress.

Print Assumptions managed_quiet_settled.
Print Assumptions managed_quiet_without_pending.
Print Assumptions managed_quiet_has_no_disposed_fiber.
Print Assumptions ranked_managed_quiet_settled.
