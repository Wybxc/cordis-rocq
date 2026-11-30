(** Quiet retirement for guarded invocation expiry. *)
From Stdlib Require Import List Bool PeanoNat Lia Wf_nat Permutation
  Relations.Relation_Operators.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery
  Runtime Dynamic Progress Termination.
From Cordis Require Import Ext.Intersect Ext.IntersectLive Ext.InvocationIntersect
  Ext.InvocationHolds Ext.InvocationOutcomes Ext.InvocationScheduler.
Import ListNotations.

Section Drain.
  Context {K : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) {C E : Type} (program : C -> @IComponent K S C E).
  Local Notation St := (@State K S C).
  Local Notation Inv := (@InvocationState K S C).
  Local Notation Fib := (@Fiber K S C).
  Local Notation Table := (progE S program None).
  Local Notation Step := (invocation_step keq S program).
  Local Notation IStep := (istep keq S program).

  Lemma core_retained_disposal table s after label n (f g : Fib) :
    WF keq S table s ->
    Calculus.step keq S table s label = Some after ->
    fibers S s n = Some f -> fibers S after n = Some g ->
    disposed S f = true -> disposed S g = true.
  Proof.
    intros WellFormed Accepted Before After Disposed.
    assert (Relife : forall mid actor a l,
      fibers S s actor = Some a ->
      (forall i x, fibers S s i = Some x -> fibers S mid i = Some x) ->
      fibers S (set_life S mid actor a l) n = Some g -> disposed S g = true).
    { intros mid actor a l Actor Keeps At.
      apply fibers_set_life_inv in At as [[-> ->]|[_ At]].
      - rewrite Before in Actor. now injection Actor as <-.
      - rewrite (Keeps _ _ Before) in At. now injection At as <-. }
    assert (Dispose : forall actor a,
      fibers S (set_fiber S s actor
        (mkFiber S (Calculus.comp S a) (parent S a) true (life S a))) n = Some g ->
      disposed S g = true).
    { intros actor a At. apply fibers_set_fiber_inv in At as [[_ ->]|[_ At]].
      - reflexivity.
      - rewrite Before in At. now injection At as <-. }
    destruct label as [c|a|a|a|a|a|a|a|a|a|a|a i|a]; cbn [Calculus.step] in Accepted.
    - destruct (conflict keq S table s c); [discriminate|]. injection Accepted as <-.
      cbn in After. unfold fupd in After. destruct (Nat.eqb_spec n (next S s)) as [->|_].
      + pose proof (wf_names keq S table s WellFormed _ _ Before). lia.
      + rewrite Before in After. now injection After as <-.
    - destruct (fibers S s a) as [f0|]; [|discriminate].
      injection Accepted as <-. eauto.
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [[z|]| | |]; try discriminate.
      injection Accepted as <-. exact (Relife _ _ _ _ Actor (fun _ _ At => At) After).
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [[z|]| | |]; try discriminate.
      destruct (target S table s a); [|discriminate].
      injection Accepted as <-. exact (Relife _ _ _ _ Actor (fun _ _ At => At) After).
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [|P acc view| |] eqn:Life; try discriminate.
      destruct (may_step keq S table s a P view); [|discriminate].
      injection Accepted as <-.
      destruct (load_step_shape keq S table s a f0 P acc view WellFormed Actor Life)
        as (mid & l & Equation & [Keeps _] & _).
      rewrite Equation in After. exact (Relife _ _ _ _ Actor Keeps After).
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [|P acc view| |]; try discriminate.
      destruct (target_is keq S table s a view); [discriminate|].
      injection Accepted as <-. exact (Relife _ _ _ _ Actor (fun _ _ At => At) After).
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [| |acc view|]; try discriminate.
      destruct (target_is keq S table s a view); [discriminate|].
      injection Accepted as <-. exact (Relife _ _ _ _ Actor (fun _ _ At => At) After).
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [| | |[|u acc] view z]; try discriminate.
      destruct (held S s a (u :: acc)); [discriminate|].
      destruct (undo_step_shape keq S s after a f0 u acc view z Accepted) as (mid & -> & Keep).
      eapply Relife; [exact Actor| |exact After]. now rewrite Keep.
    - destruct (fibers S s a) as [f0|]; [|discriminate].
      destruct (life S f0) as [| | |[|[k p t undo|k p|child] acc] view z]; try discriminate.
      destruct (fibers S s child) as [child_f|]; [|discriminate].
      destruct (held S s a (USpawn S child :: acc) || disposed S child_f); [discriminate|].
      injection Accepted as <-. eauto.
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [| | |[|u acc] view z]; try discriminate.
      injection Accepted as <-. exact (Relife _ _ _ _ Actor (fun _ _ At => At) After).
    - destruct (fibers S s a) as [f0|]; [|discriminate].
      destruct (life S f0) as [z| | |]; try discriminate.
      destruct (disposed S f0 && negb (has_child S s a)); [|discriminate].
      injection Accepted as <-.
      cbn in After. unfold fupd in After. destruct (Nat.eqb n a); [discriminate|].
      rewrite Before in After. now injection After as <-.
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (life S f0) as [| |acc view|]; try discriminate.
      destruct (nth_error (reacts S (table (Calculus.comp S f0))) i) as [child|]; [|discriminate].
      destruct (disposed S f0 || conflict keq S table s child); [discriminate|].
      injection Accepted as <-.
      eapply Relife; [exact Actor| |exact After].
      intros j x At. cbn. unfold fupd. destruct (Nat.eqb_spec j (next S s)) as [->|_].
      + pose proof (wf_names keq S table s WellFormed _ _ At). lia.
      + exact At.
    - destruct (fibers S s a) as [f0|] eqn:Actor; [|discriminate].
      destruct (disposed S f0); [discriminate|].
      destruct (life S f0); try discriminate; injection Accepted as <-;
        exact (Relife _ _ _ _ Actor (fun _ _ At => At) After).
  Qed.

  Context (ceq : forall a b : C, {a = b} + {a <> b}) (budget : nat).
  Hypothesis bounded : forall c, Bounded S budget (ibody S (program c)).

  Definition retains_metadata (s after : St) : Prop :=
    next S s <= next S after /\
    forall n g, n < next S s -> fibers S after n = Some g ->
      exists f, fibers S s n = Some f /\ parent S g = parent S f /\
        (disposed S f = true -> disposed S g = true).

  Local Notation Invariant := (IInv keq S program budget).

  Lemma native_retains_metadata s label after :
    Invariant s -> IStep s label = Some after -> retains_metadata s after.
  Proof.
    intros Inv Native.
    assert (Core : forall table l, WF keq S table s ->
      Calculus.step keq S table s l = Some after -> retains_metadata s after).
    { intros table l WellFormed Accepted.
      split; [exact (step_next keq S table s after l Accepted)|].
      intros n g Older At.
      destruct (fibers S s n) as [f|] eqn:Prior.
      - exists f. split; [reflexivity|]. split.
        + exact (proj1 (proj2 (fiber_step keq S table s after l n f g
            WellFormed Accepted Prior At))).
        + exact (core_retained_disposal table s after l n f g WellFormed Accepted Prior At).
      - destruct (new_fiber keq S table s after l n g WellFormed Accepted Prior At) as [Name _].
        lia. }
    pose proof (ii_wf keq S program budget _ Inv) as WellFormed.
    destruct label as [l|owner handler event]; cbn [istep] in Native.
    - exact (Core Table l WellFormed Native).
    - apply (Core (tbl S ceq program s (Some event)) (OReact owner handler)).
      + exact (wf_tbl keq S ceq program s (Some event) s WellFormed).
      + exact (react_tbl keq S ceq program s s after owner handler event Native).
  Qed.

  Lemma native_run_retains_metadata s word after :
    Invariant s -> irun keq S program s word = Some after -> retains_metadata s after.
  Proof.
    revert s. induction word as [|label rest IH]; intros s Inv Accepted; cbn [irun] in Accepted.
    - injection Accepted as <-. split; [lia|]. intros n g _ At. now exists g.
    - destruct (IStep s label) as [mid|] eqn:StepAt; [|discriminate].
      destruct (native_retains_metadata _ _ _ Inv StepAt) as [Clock First].
      destruct (IH _ (iinv_step keq S ceq program budget bounded _ _ _ Inv StepAt) Accepted)
        as [Clock' Rest].
      split; [lia|]. intros n g Older At.
      destruct (Rest n g ltac:(lia) At) as (mid_f & Mid & Parent' & Disposed').
      destruct (First n mid_f Older Mid) as (f & Prior & Parent & Disposed).
      exists f. split; [exact Prior|]. split; [congruence|auto].
  Qed.

  Definition recorded_child (s : Inv) : Prop :=
    forall owner child, In (owner, child) (admitted S s) ->
      child < next S (underlying S s) /\
      forall f, fibers S (underlying S s) child = Some f ->
        parent S f = Some owner /\
        (In child (outcome_ids S s) -> disposed S f = true).

  Lemma accepted_terminal_disposes s label after child f :
    Step s label = Some after -> terminal_child label = Some child ->
    fibers S (underlying S after) child = Some f -> disposed S f = true.
  Proof.
    intros Accepted Written At.
    assert (Dispose : IStep (underlying S s) (ICore (ODispose child)) =
        Some (underlying S after)).
    { destruct label as [l|owner handler event|scope|scope]; cbn in Written; try discriminate.
      - injection Written as <-. now apply (settle_scope_projects keq S program _ _ HostConfirmed).
      - injection Written as <-. cbn [invocation_step] in Accepted.
        destruct (blocks_retirement S s scope); [|discriminate].
        now apply (settle_scope_projects keq S program _ _ ForcedExpired). }
    cbn [istep Calculus.step] in Dispose.
    destruct (fibers S (underlying S s) child) as [prior|]; [|discriminate].
    injection Dispose as Updated.
    rewrite <- Updated in At. apply fibers_set_fiber_inv in At as [[_ ->]|[Different _]];
      [reflexivity|contradiction].
  Qed.

  Lemma step_keeps_recorded_child s label after :
    invocation_reachable keq S program s -> recorded_child s ->
    Step s label = Some after -> recorded_child after.
  Proof.
    intros Reach Rows Accepted owner child Row.
    pose proof (reachable_has_intersect_invariant keq S program ceq budget bounded _ Reach) as Inv.
    pose proof (invocation_reachable_step keq S program s label after Reach Accepted) as NextReach.
    pose proof (reachable_has_intersect_invariant keq S program ceq budget bounded _ NextReach) as NextInv.
    destruct (step_projects keq S program s label after Accepted) as [word Path].
    destruct (native_run_retains_metadata _ _ _ Inv Path) as [Clock Frame].
    pose proof (step_records_only_its_terminal_child keq S program _ _ _ Accepted) as Logged.
    destruct (step_admissions_are_old_or_new keq S program s label after Accepted owner child Row)
      as [Earlier|(handler & event & -> & ->)].
    - destruct (Rows owner child Earlier) as [Older Metadata].
      split; [lia|]. intros f At.
      destruct (Frame _ _ Older At) as (prior & Before & Parent & Disposed).
      destruct (Metadata _ Before) as [Correct EarlierTerminal].
      split; [congruence|]. intro Terminal.
      destruct (terminal_child label) as [ended|] eqn:TerminalOf.
      + destruct Logged as (_ & _ & Permutation).
        apply (Permutation_in child Permutation) in Terminal. destruct Terminal as [<-|EarlierOutcome].
        * exact (accepted_terminal_disposes _ _ _ _ _ Accepted TerminalOf At).
        * now apply Disposed, EarlierTerminal.
      + rewrite Logged in Terminal. now apply Disposed, EarlierTerminal.
    - cbn [invocation_step] in Accepted.
      destruct (admit_scope_checks_open_endpoints keq S program _ _ _ _ _ Accepted)
        as (begun & Begin & _ & ->).
      pose proof (ii_wf keq S program budget _ Inv) as WellFormed.
      destruct (atomic_admission_starts_fresh_child keq S program _ _ _ _ _
        WellFormed Begin) as (_ & c & view & Fresh).
      split.
      + exact (wf_names keq S Table _ (ii_wf keq S program budget _ NextInv) _ _ Fresh).
      + cbn [underlying]. intros f At. rewrite Fresh in At. injection At as <-.
        split; [reflexivity|]. intro Terminal.
        exfalso.
        destruct (reachable_outcomes_are_distinct_admitted_scopes keq S program _ Reach) as [_ Included].
        change (In (next S (underlying S s)) (outcome_ids S s)) in Terminal.
        apply Included, in_map_iff in Terminal as ([original child] & Same & Existing).
        cbn in Same. subst child. destruct (Rows original _ Existing) as [Older _]. lia.
  Qed.

  Theorem reachable_recorded_child s :
    invocation_reachable keq S program s -> recorded_child s.
  Proof.
    intros [word Accepted].
    assert (Run : forall from to,
      invocation_reachable keq S program from -> recorded_child from ->
      invocation_run keq S program from word = Some to -> recorded_child to).
    { clear Accepted. induction word as [|label rest IH]; intros from to Reach Rows Path; cbn [invocation_run] in Path.
      - now injection Path as <-.
      - destruct (Step from label) as [mid|] eqn:Move; [|discriminate].
        exact (IH mid to (invocation_reachable_step keq S program _ _ _ Reach Move)
          (step_keeps_recorded_child _ _ _ Reach Rows Move) Path). }
    assert (InitialReach : invocation_reachable keq S program (initial S))
      by (exists []; reflexivity).
    assert (InitialRows : recorded_child (initial S)) by (intros owner child []).
    exact (Run _ _ InitialReach InitialRows Accepted).
  Qed.

  Lemma pending_is_unlogged s n :
    invocation_reachable keq S program s -> pending_scope S s n = true ->
    exists owner, In (owner, n) (admitted S s) /\ ~ In n (outcome_ids S s).
  Proof.
    intros Reach Pending. unfold pending_scope in Pending.
    destruct (fibers S (underlying S s) n) as [f|] eqn:At; [|discriminate].
    apply andb_true_iff in Pending as [NotDisposed Find].
    apply negb_true_iff in NotDisposed.
    apply existsb_exists in Find as ([owner id] & Row & Named).
    cbn in Named. apply Nat.eqb_eq in Named as ->.
    exists owner. split; [exact Row|]. intro Logged.
    destruct (reachable_recorded_child _ Reach owner id Row) as [_ Physical].
    destruct (Physical _ At) as [_ Disposed]. specialize (Disposed Logged). congruence.
  Qed.

  Lemma quiet_pending_requires_open_endpoints s n :
    invocation_reachable keq S program s -> scheduler_quiet keq S program s ->
    blocks_retirement S s n = true -> pending_scope S s n = false.
  Proof.
    intros Reached Quiet Blocks.
    destruct (pending_scope S s n) eqn:Pending; [|reflexivity].
    destruct (pending_is_unlogged _ _ Reached Pending) as (owner & Row & Unlogged).
    pose proof (quiet_has_no_retirement_blocking_unsettled_scope
      keq S program ceq budget bounded _ owner n Reached Quiet Row Unlogged) as Open.
    congruence.
  Qed.

  Lemma closed_owner_blocks_child (s : Inv) actor child f :
    closing S (underlying S s) actor = true ->
    fibers S (underlying S s) child = Some f ->
    parent S f = Some actor -> blocks_retirement S s child = true.
  Proof.
    intros Shut At Owner. unfold blocks_retirement. apply orb_true_iff. right.
    unfold captured_endpoint_closing. now rewrite At, Owner, Shut.
  Qed.

  Lemma closed_provider_blocks_scope (s : Inv) n f k p b :
    closing S (underlying S s) (Calculus.owner S b) = true ->
    fibers S (underlying S s) n = Some f ->
    In (k,p) (view_of S (life S f)) ->
    binds S (underlying S s) k = Some b -> pid S b = p ->
    blocks_retirement S s n = true.
  Proof.
    intros Shut At Holds Binding PID. unfold blocks_retirement. apply orb_true_iff. right.
    unfold captured_endpoint_closing. rewrite At. apply orb_true_iff. right. apply existsb_exists.
    exists (k,p). split; [exact Holds|]. unfold captured_provider_closing. cbn.
    now rewrite Binding, PID, Nat.eqb_refl, Shut.
  Qed.

  Lemma native_quiet_when_allowed s n label :
    scheduler_quiet keq S program s ->
    In label (@lifecycle_labels C n) -> core_allowed S s label = true ->
    Calculus.step keq S Table (underlying S s) label = None.
  Proof.
    intros Quiet Kind Allowed.
    destruct (Calculus.step keq S Table (underlying S s) label) as [native|] eqn:Move;
      [|reflexivity].
    exfalso. apply (Quiet (InvState S native (admitted S s) (confirmed S s) (expired S s))).
    left. exists n, label. split; [exact Kind|].
    cbn [invocation_step]. rewrite Allowed. unfold core_transition. cbn [istep].
    now rewrite Move.
  Qed.

  Lemma some_live_child (s : Inv) actor :
    live_scope S s actor = true ->
    exists child f, In (actor, child) (admitted S s) /\
      fibers S (underlying S s) child = Some f.
  Proof.
    unfold live_scope. intros Found.
    apply existsb_exists in Found as ([owner child] & Row & Check).
    cbn in Check. apply andb_true_iff in Check as [Named At].
    apply Nat.eqb_eq in Named as ->.
    destruct (fibers S (underlying S s) child) eqn:Located; [|discriminate].
    now exists child, f.
  Qed.

  Lemma quiet_live_child_of_closing_owner s actor child f :
    invocation_reachable keq S program s -> scheduler_quiet keq S program s ->
    closing S (underlying S s) actor = true ->
    In (actor, child) (admitted S s) -> fibers S (underlying S s) child = Some f ->
    parent S f = Some actor /\ disposed S f = true.
  Proof.
    intros Reached Quiet Shut Row At.
    destruct (reachable_recorded_child _ Reached _ _ Row) as [_ Metadata].
    destruct (Metadata _ At) as [Parent IfLogged]; split; [exact Parent|].
    apply IfLogged. destruct (in_dec Nat.eq_dec child (outcome_ids S s)) as [Logged|Unlogged];
      [exact Logged|].
    pose proof (quiet_has_no_retirement_blocking_unsettled_scope
      keq S program ceq budget bounded _ actor child Reached Quiet Row Unlogged) as Open.
    pose proof (closed_owner_blocks_child _ _ _ _ Shut At Parent) as Blocks. congruence.
  Qed.

  Context (rank : C -> nat) (bound : nat).
  Hypothesis ranked : forall c c', IAbove S program c c' -> rank c < rank c'.
  Hypothesis rank_bounded : forall c, rank c <= bound.

  (** A completed host report is not required for clean retirement. Any
      unsettled fiber at a scheduler-quiet endpoint is an invocation whose
      own lifetime and exact captured endpoints are still open. *)
  Theorem scheduler_quiet_settled s :
    invocation_reachable keq S program s -> scheduler_quiet keq S program s ->
    forall n f, fibers S (underlying S s) n = Some f ->
      settled_fiber S Table (underlying S s) n f \/
      (exists owner, In (owner, n) (admitted S s) /\
        ~ In n (outcome_ids S s) /\ blocks_retirement S s n = false).
  Proof.
    intros Reach Quiet.
    pose proof (reachable_has_intersect_invariant keq S program ceq budget bounded _ Reach) as Inv.
    set (native := underlying S s).
    pose proof (ii_wf keq S program budget _ Inv) as W.
    pose proof (ii_pid keq S program budget _ Inv) as Unique.
    pose proof (ii_spawn keq S program budget _ Inv) as Spawns.
    fold native in Inv, W, Unique, Spawns.
    assert (NativeQuiet : forall n label, In label (@lifecycle_labels C n) ->
      core_allowed S s label = true -> Calculus.step keq S Table native label = None)
      by exact (fun n label => native_quiet_when_allowed s n label Quiet).
    assert (NoLoad : forall n f P acc view, fibers S native n = Some f ->
      pending_scope S s n = false -> life S f = Loading S P acc view -> False).
    { intros n f P acc view At Pending Life.
      pose proof (NativeQuiet n (LStep n) ltac:(cbn; tauto) eq_refl) as StepNone.
      pose proof (NativeQuiet n (LDivert n) ltac:(cbn; tauto)
        ltac:(unfold core_allowed; cbn; rewrite Pending; reflexivity)) as DivertNone.
      cbn [Calculus.step] in StepNone, DivertNone. rewrite At, Life in StepNone, DivertNone.
      destruct P; cbn [may_step] in StepNone; try discriminate.
      destruct (target_is keq S Table native n view); discriminate. }
    assert (NoLeave : forall n f acc view, fibers S native n = Some f ->
      pending_scope S s n = false -> life S f = Active S acc view ->
      target S Table native n = Some view).
    { intros n f acc view At Pending Life.
      pose proof (NativeQuiet n (LLeave n) ltac:(cbn; tauto)
        ltac:(unfold core_allowed; cbn; rewrite Pending; reflexivity)) as LeaveNone.
      cbn [Calculus.step] in LeaveNone. rewrite At, Life in LeaveNone.
      destruct (target_is keq S Table native n view) eqn:Is; [|discriminate].
      now apply (target_is_spec keq S Table) in Is. }
    assert (NoRemove : forall n f, fibers S native n = Some f ->
      is_installed S (life S f) = false -> disposed S f = false).
    { intros n f At Inactive. destruct (disposed S f) eqn:Disposed; [|reflexivity].
      assert (NotPending : pending_scope S s n = false).
      { unfold pending_scope. fold native. now rewrite At, Disposed. }
      assert (NoChild : live_scope S s n = false).
      { destruct (live_scope S s n) eqn:Found; [|reflexivity].
        destruct (some_live_child _ _ Found) as (child & cf & Row & Child).
        destruct (reachable_recorded_child _ Reach n child Row) as [_ Metadata].
        destruct (Metadata _ Child) as [Parent _].
        destruct (wf_parent keq S Table native W child cf n Child Parent)
          as (actual & Actor & Installed & _).
        rewrite At in Actor. injection Actor as <-. congruence. }
      pose proof (NativeQuiet n (LRemove n) ltac:(cbn; tauto)
        ltac:(unfold core_allowed; cbn; rewrite NotPending, NoChild; reflexivity)) as RemoveNone.
      pose proof (has_child_inactive keq S Table native n f W At Inactive) as NoNativeChild.
      destruct (life S f) as [z| | |] eqn:Life; try discriminate.
      cbn [Calculus.step] in RemoveNone. now rewrite At, Life, Disposed, NoNativeChild in RemoveNone. }
    assert (RankWF : well_founded (fun dependent provider => IAbove S program provider dependent)).
    { apply (well_founded_lt_compat C (fun c => bound - rank c)).
      intros dependent provider Above.
      specialize (ranked _ _ Above). pose proof (rank_bounded dependent). lia. }
    assert (NoUnloading : forall c n f, fibers S native n = Some f ->
      Calculus.comp S f = c -> pending_scope S s n = false ->
      forall acc view failure, life S f <> Unloading S acc view failure).
    { intros c. induction (RankWF c) as [c _ IH].
      intros n f At Component NotPending acc view failure Life.
      assert (Shut : closing S native n = true).
      { unfold closing. rewrite At, Life. now apply orb_true_r. }
      assert (Blocked : forall m g, fibers S native m = Some g ->
        IAbove S program c (Calculus.comp S g) -> pending_scope S s m = false ->
        target S Table native m = None -> is_installed S (life S g) = true -> False).
      { intros m g Child Above NoPending Target Installed.
        destruct (life S g) as [z|P a v|a v|a v z] eqn:ChildLife.
        - discriminate.
        - exact (NoLoad _ _ _ _ _ Child NoPending ChildLife).
        - pose proof (NoLeave _ _ _ _ Child NoPending ChildLife). congruence.
        - exact (IH _ Above m g Child eq_refl NoPending a v z ChildLife). }
      assert (BlockedChild : forall m g, fibers S native m = Some g ->
        In (USpawn S m) (acc_of S (life S f)) -> disposed S g = true -> False).
      { intros m g Child Spawn Disposed.
        assert (Target : target S Table native m = None) by (unfold target; now rewrite Child, Disposed).
        assert (ChildNotPending : pending_scope S s m = false).
        { unfold pending_scope. fold native. now rewrite Child, Disposed. }
        destruct (is_installed S (life S g)) eqn:Installed.
        - apply (Blocked m g Child); [|exact ChildNotPending|exact Target|exact Installed].
          right. rewrite <- Component. exact (Spawns n f m g At Spawn Child).
        - pose proof (NoRemove m g Child Installed). congruence. }
      assert (NoLive : live_scope S s n = false).
      { destruct (live_scope S s n) eqn:Live; [|reflexivity].
        destruct (some_live_child _ _ Live) as (m & g & Row & AtChild).
        destruct (quiet_live_child_of_closing_owner _ _ _ _ Reach Quiet Shut Row AtChild)
          as [Parent Disposed].
        destruct (wf_parent keq S Table native W m g n AtChild Parent)
          as (actual & Actor & _ & Spawn).
        rewrite At in Actor. injection Actor as <-.
        exact (False_rect _ (BlockedChild _ _ AtChild Spawn Disposed)). }
      assert (Allowed : forall label, retiring_actor label = Some n ->
        may_revoke_view label = Some n -> core_allowed S s label = true).
      { intros label Retires Revokes. unfold core_allowed.
        now rewrite Retires, Revokes, NoLive, NotPending. }
      destruct acc as [|u acc].
      { pose proof (NativeQuiet n (LUnloaded n) ltac:(cbn; tauto)
          (Allowed (LUnloaded n) eq_refl eq_refl)) as UnloadedNone.
        cbn [Calculus.step] in UnloadedNone. now rewrite At, Life in UnloadedNone. }
      assert (NoRelied : forall k p, In (UProv S k p) (u :: acc) ->
        relied S native n p = true -> False).
      { intros k p InAcc Relied.
        unfold relied in Relied. apply existsb_exists in Relied as (m & _ & Found).
        apply andb_true_iff in Found as [_ Resolves].
        unfold resolves in Resolves.
        destruct (fibers S native m) as [g|] eqn:Child; [|discriminate].
        apply andb_true_iff in Resolves as [Installed Captured].
        apply existsb_exists in Captured as ([k' p'] & InView & PID). cbn in PID.
        apply Nat.eqb_eq in PID as ->.
        assert (Undo : In (UProv S k p) (acc_of S (life S f))) by (rewrite Life; exact InAcc).
        destruct (wf_uprov keq S Table native W n f k p At Undo) as (b & Binding & SamePID & Owner).
        destruct (wf_view keq S Table native W m g k' p Child InView) as (b' & Binding' & PID' & _).
        assert (k' = k) by (apply (Unique k' k b' b Binding' Binding); congruence).
        subst k'.
        assert (Dependency : In k (deps S (Table (Calculus.comp S g)))).
        { pose proof (wf_view_keys keq S Table native W m g Child Installed) as Keys.
          unfold fdeps in Keys. rewrite <- Keys. apply in_map_iff. exists (k,p); auto. }
        apply (Blocked m g Child); [| | |exact Installed].
        - left. exists k. split; [|exact Dependency].
          destruct (wf_bind keq S Table native W k b Binding) as (provider & AtProvider & _ & Provides & _).
          rewrite Owner, At in AtProvider. injection AtProvider as <-.
          rewrite <- Component. exact (kmem_In keq k _ Provides).
        - apply (quiet_pending_requires_open_endpoints _ _ Reach Quiet).
          apply (closed_provider_blocks_scope s m g k p b); try assumption.
          now rewrite Owner.
        - apply (target_none S Table native m g k Child Dependency).
          unfold visible. now rewrite Binding, Owner, At, Life. }
      assert (Unheld : held S native n (u :: acc) = false).
      { destruct (held S native n (u :: acc)) eqn:Held; [|reflexivity].
        exfalso. unfold held in Held. apply existsb_exists in Held as (reason & InAcc & Holding).
        destruct reason as [|k p|]; try discriminate. exact (NoRelied _ _ InAcc Holding). }
      pose proof (NativeQuiet n (LUndo n) ltac:(cbn; tauto) (Allowed (LUndo n) eq_refl eq_refl)) as UndoNone.
      cbn [Calculus.step] in UndoNone. rewrite At, Life, Unheld in UndoNone.
      destruct u as [k p tok undo|k p|m]; cbn [undo_step] in UndoNone.
      - destruct (binds S native k) as [b|]; [destruct (Nat.eqb (pid S b) p)|]; discriminate.
      - destruct (relied S native n p) eqn:Relied.
        + exact (NoRelied k p (or_introl eq_refl) Relied).
        + destruct (binds S native k) as [b|]; [destruct (Nat.eqb (pid S b) p)|]; discriminate.
      - destruct (fibers S native m) as [g|] eqn:Child; [|discriminate].
        pose proof (NativeQuiet n (LRetireChild n) ltac:(cbn; tauto)
          (Allowed (LRetireChild n) eq_refl eq_refl)) as RetireNone.
        cbn [Calculus.step] in RetireNone. rewrite At, Life, Child, Unheld in RetireNone.
        destruct (disposed S g) eqn:Disposed; [|discriminate].
        apply (BlockedChild m g Child); [rewrite Life; now left|exact Disposed]. }
    intros n f At. destruct (pending_scope S s n) eqn:Pending.
    - right. destruct (pending_is_unlogged _ _ Reach Pending) as (owner & Row & Unlogged).
      exists owner. repeat split; try assumption.
      exact (quiet_has_no_retirement_blocking_unsettled_scope
        keq S program ceq budget bounded _ owner n Reach Quiet Row Unlogged).
    - left. unfold settled_fiber.
      destruct (life S f) as [[z|]|P acc view|acc view|acc view failure] eqn:Life.
      + exact (NoRemove n f At ltac:(rewrite Life; reflexivity)).
      + split; [exact (NoRemove n f At ltac:(rewrite Life; reflexivity))|].
        pose proof (NativeQuiet n (LBegin n) ltac:(cbn; tauto) eq_refl) as BeginNone.
        cbn [Calculus.step] in BeginNone. rewrite At, Life in BeginNone.
        destruct (target S Table native n); congruence.
      + exfalso. exact (NoLoad _ _ _ _ _ At Pending Life).
      + exact (NoLeave _ _ _ _ At Pending Life).
      + exfalso. exact (NoUnloading _ _ _ At eq_refl Pending _ _ _ Life).
  Qed.
  Corollary quiet_has_no_disposed_fiber s n f :
    invocation_reachable keq S program s -> scheduler_quiet keq S program s ->
    fibers S (underlying S s) n = Some f -> disposed S f = false.
  Proof.
    intros Reach Quiet At.
    destruct (scheduler_quiet_settled _ Reach Quiet _ _ At) as [Settled|(owner & Row & Missing & _)].
    - unfold settled_fiber in Settled.
      destruct (life S f) as [[failure|]|P acc view|acc view|acc view failure]; try contradiction.
      + exact Settled.
      + exact (proj1 Settled).
      + unfold target in Settled. rewrite At in Settled.
        destruct (disposed S f); congruence.
    - destruct (reachable_unlogged_scope_is_physically_pinned keq S program ceq budget bounded
        _ Reach owner n Row Missing) as (view & actual & Found & _ & Disposed & _).
      now rewrite At in Found; injection Found as <-.
  Qed.
  Corollary quiet_has_no_unloading_fiber s n f acc view failure :
    invocation_reachable keq S program s -> scheduler_quiet keq S program s ->
    fibers S (underlying S s) n = Some f -> life S f <> Unloading S acc view failure.
  Proof.
    intros Reach Quiet At Life.
    destruct (scheduler_quiet_settled _ Reach Quiet _ _ At) as [Settled|(_ & _ & _ & Open)].
    - unfold settled_fiber in Settled. now rewrite Life in Settled.
    - unfold blocks_retirement, closing in Open.
      rewrite At, Life, orb_true_r in Open. discriminate.
  Qed.

  Lemma scheduler_step_keeps_reachable before after :
    invocation_reachable keq S program before ->
    scheduler_step keq S program after before ->
    invocation_reachable keq S program after.
  Proof.
    intros Reach [(_ & label & _ & Accepted)|(child & Accepted)].
    - exact (invocation_reachable_step keq S program before (Core label) after Reach Accepted).
    - exact (invocation_reachable_step keq S program before (Expire child) after Reach Accepted).
  Qed.

  Lemma scheduler_suffix_keeps_reachable before after :
    invocation_reachable keq S program before ->
    clos_refl_trans_1n Inv (fun current next => scheduler_step keq S program next current)
      before after ->
    invocation_reachable keq S program after.
  Proof.
    intros Reached Steps. revert Reached. induction Steps; intros Reached; [exact Reached|].
    apply IHSteps. eapply scheduler_step_keeps_reachable; eassumption.
  Qed.

  (** Any maximal execution of the scheduler is finite. Its quiet endpoint
      has drained all native retirement, with no host confirmation step. *)
  Corollary lifecycle_and_expiry_drain s :
    invocation_reachable keq S program s ->
    Acc (scheduler_step keq S program) s /\
    forall terminal,
      clos_refl_trans_1n Inv (fun before after => scheduler_step keq S program after before)
        s terminal ->
      scheduler_quiet keq S program terminal ->
      forall n f, fibers S (underlying S terminal) n = Some f ->
        disposed S f = false /\
        (forall acc view failure, life S f <> Unloading S acc view failure).
  Proof.
    intros Reach. split.
    - exact (lifecycle_and_expiry_terminate
        keq S program ceq budget bounded rank bound ranked rank_bounded s Reach).
    - intros terminal Steps Quiet n f At.
      pose proof (scheduler_suffix_keeps_reachable _ _ Reach Steps) as Reached.
      split; [exact (quiet_has_no_disposed_fiber _ _ _ Reached Quiet At)|].
      intros acc view failure.
      exact (quiet_has_no_unloading_fiber _ _ _ _ _ _ Reached Quiet At).
  Qed.
End Drain.

Print Assumptions reachable_recorded_child.
Print Assumptions scheduler_quiet_settled.
Print Assumptions quiet_has_no_disposed_fiber.
Print Assumptions quiet_has_no_unloading_fiber.
Print Assumptions lifecycle_and_expiry_drain.
