(** * Admission and acknowledgment of asynchronous invocations

    An admitted snapshot pins its owner and captured generations. Closing a
    generation excludes fresh admissions, while a local subscope can inherit
    already-held authority. The host supplies dispatch and settlement facts. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Import ListNotations.

Inductive GenerationPhase := Absent | Accepting | Closing | Released.
Inductive ScopePhase := Running | Finishing | Acknowledged.

Section InvocationAdmission.
  Context {Generation Key Grant Request : Type}.
  Context (generation_eq_dec : forall x y : Generation, {x = y} + {x <> y}).

  Record Snapshot := capture {
    owner : Generation;
    providers : list (Key * Generation);
    extra_pins : list Generation;
    grants : list Grant
  }.

  Definition pins view := owner view :: map snd (providers view) ++ extra_pins view.
  Definition valid_view view := NoDup (map fst (providers view)).

  Record Scope := scope {
    captured : Snapshot;
    ancestors : list nat;
    scope_phase : ScopePhase;
    revoked : bool
  }.

  Definition make_scope view parents := scope view parents Running false.
  Definition with_phase x p := scope (captured x) (ancestors x) p (revoked x).
  Definition with_revocation x := scope (captured x) (ancestors x) (scope_phase x) true.
  Definition live x := scope_phase x <> Acknowledged.

  Record State := state {
    phase_of : Generation -> GenerationPhase;
    scope_at : nat -> option Scope;
    next_id : nat
  }.

  Definition initial := state (fun _ => Absent) (fun _ => None) 0.
  Definition set_generation s gen p :=
    state (fun other => if generation_eq_dec gen other then p else phase_of s other)
      (scope_at s) (next_id s).
  Definition set_scope s id x :=
    state (phase_of s) (fun other => if id =? other then Some x else scope_at s other) (next_id s).
  Definition allocate s x :=
    let updated := set_scope s (next_id s) x in state (phase_of s) (scope_at updated) (S (next_id s)).

  Definition unrevoked_ancestor s id :=
    exists x, scope_at s id = Some x /\ live x /\ revoked x = false.
  Definition may_enter s x :=
    scope_phase x = Running /\ revoked x = false /\ Forall (unrevoked_ancestor s) (ancestors x).

  Inductive origin_context (s : State) : option nat -> list nat -> Prop :=
  | host_context : origin_context s None []
  | nested_context id x :
      scope_at s id = Some x -> may_enter s x ->
      origin_context s (Some id) (id :: ancestors x).

  Definition children_drained s id :=
    forall child x, scope_at s child = Some x -> hd_error (ancestors x) = Some id ->
      scope_phase x = Acknowledged.

  Definition held s gen :=
    exists id x, scope_at s id = Some x /\ live x /\ In gen (pins (captured x)).
  Definition present phase := phase = Accepting \/ phase = Closing.
  Definition holds_present s := forall g, held s g -> present (phase_of s g).

  Variable dispatch : State -> option nat -> Request -> option Snapshot.
  Variable host_settled : State -> nat -> Prop.
  Variable generation_settled : State -> Generation -> Prop.

  Inductive Event :=
  | Publish (g : Generation)
  | Close (g : Generation)
  | Release (g : Generation)
  | Admit (origin : option nat) (request : Request)
  | Delegate (parent : nat)
  | Revoke (id : nat)
  | BodyEnd (id : nat)
  | Ack (id : nat).

  Inductive step : State -> Event -> State -> Prop :=
  | publish s gen :
      phase_of s gen = Absent -> step s (Publish gen) (set_generation s gen Accepting)
  | close s gen :
      phase_of s gen = Accepting -> step s (Close gen) (set_generation s gen Closing)
  | release s gen :
      phase_of s gen = Closing -> generation_settled s gen -> ~ held s gen ->
      step s (Release gen) (set_generation s gen Released)
  | admit s origin request view parents :
      origin_context s origin parents ->
      dispatch s origin request = Some view -> valid_view view ->
      Forall (fun g => phase_of s g = Accepting) (pins view) ->
      scope_at s (next_id s) = None ->
      step s (Admit origin request) (allocate s (make_scope view parents))
  | delegate s parent x :
      scope_at s parent = Some x -> may_enter s x -> scope_at s (next_id s) = None ->
      step s (Delegate parent) (allocate s (make_scope (captured x) (parent :: ancestors x)))
  | revoke s id x :
      scope_at s id = Some x -> live x -> revoked x = false ->
      step s (Revoke id) (set_scope s id (with_revocation x))
  | body_end s id x :
      scope_at s id = Some x -> scope_phase x = Running ->
      step s (BodyEnd id) (set_scope s id (with_phase x Finishing))
  | acknowledge s id x :
      scope_at s id = Some x -> scope_phase x = Finishing ->
      host_settled s id -> children_drained s id ->
      step s (Ack id) (set_scope s id (with_phase x Acknowledged)).

  Inductive execution : State -> list Event -> State -> Prop :=
  | exec_nil s : execution s [] s
  | exec_cons s event middle rest after :
      step s event middle -> execution middle rest after ->
      execution s (event :: rest) after.

  Lemma set_generation_same s g p : phase_of (set_generation s g p) g = p.
  Proof. unfold set_generation. cbn [phase_of]. destruct (generation_eq_dec g g); congruence. Qed.

  Lemma set_generation_other s g h p :
    g <> h -> phase_of (set_generation s g p) h = phase_of s h.
  Proof. unfold set_generation. cbn [phase_of]. destruct (generation_eq_dec g h); congruence. Qed.

  Lemma set_scope_same s id x : scope_at (set_scope s id x) id = Some x.
  Proof. unfold set_scope. cbn [scope_at]. now rewrite Nat.eqb_refl. Qed.

  Lemma set_scope_other s id query x : id <> query -> scope_at (set_scope s id x) query = scope_at s query.
  Proof. unfold set_scope. cbn [scope_at]. intros Other. now rewrite (proj2 (Nat.eqb_neq _ _) Other). Qed.

  Lemma allocated_at s x : scope_at (allocate s x) (next_id s) = Some x.
  Proof. apply set_scope_same. Qed.

  Lemma allocation_frames_existing s id prior x :
    scope_at s (next_id s) = None -> scope_at s id = Some prior ->
    scope_at (allocate s x) id = Some prior.
  Proof.
    intros Fresh At. unfold allocate. cbn [scope_at].
    rewrite set_scope_other; congruence.
  Qed.

  Lemma updated_preserves_existing s id x existing query :
    scope_at s query = Some existing ->
    (forall previous, query = id -> scope_at s id = Some previous ->
      captured x = captured previous /\ ancestors x = ancestors previous /\
      (revoked previous = true -> revoked x = true) /\
      (scope_phase previous = Acknowledged -> scope_phase x = Acknowledged)) ->
    exists latest, scope_at (set_scope s id x) query = Some latest /\
      captured latest = captured existing /\ ancestors latest = ancestors existing /\
      (revoked existing = true -> revoked latest = true) /\
      (scope_phase existing = Acknowledged -> scope_phase latest = Acknowledged).
  Proof.
    intros At Frame. destruct (Nat.eq_dec query id) as [-> | Other].
    - exists x. split; [apply set_scope_same|now apply Frame].
    - exists existing. rewrite set_scope_other by congruence. auto.
  Qed.

  Theorem step_preserves_captured_authority s event after id prior :
    step s event after -> scope_at s id = Some prior ->
    exists latest, scope_at after id = Some latest /\
      captured latest = captured prior /\ ancestors latest = ancestors prior /\
      (revoked prior = true -> revoked latest = true) /\
      (scope_phase prior = Acknowledged -> scope_phase latest = Acknowledged).
  Proof.
    intros Step At. destruct Step.
    all: try solve [exists prior; exact (conj At (conj eq_refl (conj eq_refl (conj (fun H => H) (fun H => H)))))].
    all: try solve [exists prior; split; [eapply allocation_frames_existing; eassumption|auto]].
    all: apply updated_preserves_existing; [exact At|].
    all: intros previous <- Known; try assert (previous = x) by congruence; subst previous;
      cbn [with_phase with_revocation captured ancestors revoked scope_phase]; repeat split; auto; congruence.
  Qed.

  Theorem execution_preserves_captured_authority s events after id prior :
    execution s events after -> scope_at s id = Some prior ->
    exists latest, scope_at after id = Some latest /\
      captured latest = captured prior /\ ancestors latest = ancestors prior /\
      (revoked prior = true -> revoked latest = true) /\
      (scope_phase prior = Acknowledged -> scope_phase latest = Acknowledged).
  Proof.
    intros Run. revert prior. induction Run as [s|s event mid rest after Step _ IH]; intros prior At.
    - exists prior. auto.
    - destruct (step_preserves_captured_authority _ _ _ _ _ Step At)
        as (current & Mid & Captured & Ancestors & Revoked & Acked).
      destruct (IH _ Mid) as (latest & AtEnd & Captured' & Ancestors' & Revoked' & Acked').
      exists latest. repeat split; try assumption; congruence || auto.
  Qed.

  Lemma held_set_generation s gen p query :
    held (set_generation s gen p) query <-> held s query.
  Proof. reflexivity. Qed.

  Lemma holds_of_update_were_held s id old updated query :
    scope_at s id = Some old -> captured updated = captured old -> (live updated -> live old) ->
    held (set_scope s id updated) query -> held s query.
  Proof.
    intros At Exact Live (hit & x & Hit & Alive & Pin).
    destruct (Nat.eq_dec hit id) as [->|Other].
    - rewrite set_scope_same in Hit. injection Hit as <-.
      exists id, old. rewrite Exact in Pin. auto.
    - rewrite set_scope_other in Hit by congruence. now exists hit, x.
  Qed.

  Lemma hold_after_allocation s child generation :
    held (allocate s child) generation -> held s generation \/ In generation (pins (captured child)).
  Proof.
    intros (id & x & Found & Alive & Pin).
    destruct (Nat.eq_dec id (next_id s)) as [->|Existing].
    - rewrite allocated_at in Found. injection Found as <-. now right.
    - left. exists id, x. unfold allocate in Found. cbn [scope_at] in Found.
      rewrite set_scope_other in Found by congruence. auto.
  Qed.

  Theorem step_preserves_all_live_pins s event after :
    holds_present s -> step s event after -> holds_present after.
  Proof.
    intros Inv Step gen Held.
    destruct Step as
      [s target NotPublished|s target WasAccepting|s target WasClosing Ready Unheld
       |s origin request view parents Origin Dispatch Valid Accepts Fresh
       |s parent x At Enter Fresh
       |s id x At Live NotRevoked|s id x At RunningBefore
       |s id x At Finished Settled Children].
    - apply held_set_generation in Held.
      destruct (generation_eq_dec target gen) as [->|Other].
      + rewrite set_generation_same. now left.
      + rewrite set_generation_other by exact Other. exact (Inv _ Held).
    - apply held_set_generation in Held.
      destruct (generation_eq_dec target gen) as [->|Other].
      + rewrite set_generation_same. now right.
      + rewrite set_generation_other by exact Other. exact (Inv _ Held).
    - apply held_set_generation in Held.
      destruct (generation_eq_dec target gen) as [->|Other]; [contradiction|].
      rewrite set_generation_other by exact Other. exact (Inv _ Held).
    - apply hold_after_allocation in Held as [Held|New]; [exact (Inv _ Held)|].
      apply Forall_forall with (x:=gen) in Accepts; [now left|exact New].
    - apply hold_after_allocation in Held as [Held|Inherited]; [exact (Inv _ Held)|].
      apply Inv. exists parent, x. split; [exact At|].
      split; [unfold live; destruct Enter as [RunningParent _]; congruence|exact Inherited].
    - apply Inv. eapply holds_of_update_were_held with (updated := with_revocation x);
        [exact At|reflexivity|tauto|exact Held].
    - apply Inv. eapply holds_of_update_were_held with (updated := with_phase x Finishing);
        [exact At|reflexivity| |exact Held].
      intros _. unfold live. congruence.
    - apply Inv. eapply holds_of_update_were_held with (updated := with_phase x Acknowledged);
        [exact At|reflexivity| |exact Held].
      unfold live. cbn [with_phase scope_phase]. intuition.
  Qed.

  Lemma execution_preserves_all_live_pins s events after :
    execution s events after -> holds_present s -> holds_present after.
  Proof.
    induction 1 as [s|s event mid rest after Step _ IH]; intro Inv; [exact Inv|].
    apply IH. eapply step_preserves_all_live_pins; eassumption.
  Qed.

  Theorem reachable_pins_never_absent_or_released events after :
    execution initial events after -> holds_present after.
  Proof.
    intro Run. eapply execution_preserves_all_live_pins; [exact Run|].
    intros g (id & x & Impossible & _). discriminate.
  Qed.

  Lemma running_is_live x : scope_phase x = Running -> live x.
  Proof. unfold live. congruence. Qed.

  Lemma allocated_scope_holds s view parents gen :
    In gen (pins view) -> held (allocate s (make_scope view parents)) gen.
  Proof.
    intro Pin. exists (next_id s), (make_scope view parents).
    split; [apply allocated_at|]. split; [apply running_is_live; reflexivity|exact Pin].
  Qed.

  Theorem admitted_snapshot_pins_atomically s origin request after :
    step s (Admit origin request) after ->
    exists view parents,
      dispatch s origin request = Some view /\ origin_context s origin parents /\ valid_view view /\
      scope_at after (next_id s) = Some (make_scope view parents) /\
      forall gen, In gen (pins view) -> phase_of s gen = Accepting /\ held after gen.
  Proof.
    intro Step. inversion Step; subst.
    exists view, parents. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [apply allocated_at|]. intros gen Pin. split; [|now apply allocated_scope_holds].
    match goal with All : Forall _ (pins view) |- _ =>
      rewrite Forall_forall in All; exact (All gen Pin)
    end.
  Qed.

  Corollary fresh_admission_rejects_nonaccepting_pin s origin request view gen after :
    dispatch s origin request = Some view -> In gen (pins view) -> phase_of s gen <> Accepting ->
    ~ step s (Admit origin request) after.
  Proof.
    intros Chosen Pin Block Step.
    destruct (admitted_snapshot_pins_atomically _ _ _ _ Step)
      as (view' & parents & Chosen' & _ & _ & _ & Accepts).
    assert (view' = view) by congruence. subst view'. apply Block. exact (proj1 (Accepts _ Pin)).
  Qed.

  Theorem delegated_scope_inherits_exact_authority s parent after :
    step s (Delegate parent) after ->
    exists x, scope_at s parent = Some x /\ may_enter s x /\
      scope_at after (next_id s) = Some (make_scope (captured x) (parent :: ancestors x)) /\
      forall gen, In gen (pins (captured x)) -> held s gen /\ held after gen.
  Proof.
    intro Step. inversion Step; subst. exists x.
    split; [assumption|]. split; [assumption|]. split; [apply allocated_at|].
    intros gen Pin. split; [|now apply allocated_scope_holds].
    exists parent, x. split; [assumption|]. split; [|exact Pin].
    apply running_is_live. now apply (proj1 H1).
  Qed.

  Theorem close_retains_live_holds s gen after :
    step s (Close gen) after ->
    phase_of after gen = Closing /\ forall h, held s h <-> held after h.
  Proof.
    inversion 1; subst; split; [apply set_generation_same|symmetry; apply held_set_generation].
  Qed.

  Theorem revoke_retains_live_holds s id after :
    step s (Revoke id) after ->
    exists x, scope_at after id = Some (with_revocation x) /\ revoked (with_revocation x) = true /\
      forall gen, held s gen <-> held after gen.
  Proof.
    intro Step. inversion Step; subst. exists x.
    split; [apply set_scope_same|]. split; [reflexivity|].
    intro gen. split.
    - intros (hit & prior & At & Live & Pin).
      destruct (Nat.eq_dec id hit) as [->|Other].
      + assert (prior = x) by congruence. subst prior.
        exists hit, (with_revocation x). split; [apply set_scope_same|exact (conj Live Pin)].
      + exists hit, prior. rewrite set_scope_other by exact Other. auto.
    - intros Held. eapply holds_of_update_were_held with (updated := with_revocation x);
        [eassumption|reflexivity|tauto|exact Held].
  Qed.

  Theorem release_requires_no_live_pin s gen after :
    step s (Release gen) after -> generation_settled s gen /\ ~ held s gen /\ phase_of after gen = Released.
  Proof. inversion 1; subst; split; [assumption|]. split; [assumption|apply set_generation_same]. Qed.

  Lemma blocked_by_revocation s id x cancelled :
    scope_at s id = Some x ->
    (id = cancelled \/ In cancelled (ancestors x)) ->
    (exists blocker, scope_at s cancelled = Some blocker /\ revoked blocker = true) ->
    ~ may_enter s x.
  Proof.
    intros At [Own|Ancestor] (blocker & Found & Revoked) [_ [Open Ancestors]].
    - subst cancelled. assert (x = blocker) by congruence. congruence.
    - apply Forall_forall with (x:=cancelled) in Ancestors; [|exact Ancestor].
      destruct Ancestors as (other & Other & _ & OtherOpen).
      assert (other = blocker) by congruence. congruence.
  Qed.

  Theorem revocation_blocks_nested_admission_and_delegation s id x cancelled :
    scope_at s id = Some x ->
    (id = cancelled \/ In cancelled (ancestors x)) ->
    (exists blocker, scope_at s cancelled = Some blocker /\ revoked blocker = true) ->
    (forall request after, ~ step s (Admit (Some id) request) after) /\
    (forall after, ~ step s (Delegate id) after).
  Proof.
    intros At Path Revoked. pose proof (blocked_by_revocation _ _ _ _ At Path Revoked) as Blocked.
    split.
    - intros request after Step.
      destruct (admitted_snapshot_pins_atomically _ _ _ _ Step) as (_ & line & _ & Origin & _).
      inversion Origin; subst. assert (x0 = x) by congruence. now subst x0.
    - intros after Step.
      destruct (delegated_scope_inherits_exact_authority _ _ _ Step) as (other & Found & Eligible & _).
      assert (other = x) by congruence. now subst other.
  Qed.

  Theorem acknowledgment_requires_real_settlement s id after :
    step s (Ack id) after ->
    host_settled s id /\ children_drained s id /\
    exists x, scope_at s id = Some x /\ scope_phase x = Finishing /\
      scope_at after id = Some (with_phase x Acknowledged).
  Proof.
    inversion 1; subst. split; [assumption|]. split; [assumption|].
    exists x. split; [assumption|]. split; [assumption|apply set_scope_same].
  Qed.

  Lemma updated_scope_stays_live s changed_id changed id x :
    scope_at s id = Some x -> live x -> (id = changed_id -> live changed) ->
    exists later, scope_at (set_scope s changed_id changed) id = Some later /\ live later.
  Proof.
    intros At Live Guard. destruct (Nat.eq_dec changed_id id) as [->|Other].
    - exists changed. split; [apply set_scope_same|now apply Guard].
    - exists x. rewrite set_scope_other by exact Other. auto.
  Qed.

  Lemma step_except_own_ack_retains_live_scope s event after id x :
    step s event after -> scope_at s id = Some x -> live x -> event <> Ack id ->
    exists later, scope_at after id = Some later /\ live later.
  Proof.
    intros Step At Live NotAck. destruct Step.
    all: try solve [now exists x].
    all: try solve [exists x; split; [eapply allocation_frames_existing; eassumption|exact Live]].
    all: apply updated_scope_stays_live with (x:=x); [exact At|exact Live|].
    - intros ->. cbn [with_revocation]. assumption.
    - intros _. unfold live. discriminate.
    - intros ->. exfalso. now apply NotAck.
  Qed.

  Lemma execution_without_own_ack_retains_live_scope s events after id x :
    execution s events after -> scope_at s id = Some x -> live x -> ~ In (Ack id) events ->
    exists later, scope_at after id = Some later /\ live later.
  Proof.
    intros Run. revert x. induction Run as [s|s event mid rest after Step _ IH]; intros x At Live NoAck.
    - now exists x.
    - assert (NotHead : event <> Ack id) by (intro Same; apply NoAck; now left).
      destruct (step_except_own_ack_retains_live_scope _ _ _ _ _ Step At Live NotHead)
        as (current & AtMid & Still).
      apply (IH _ AtMid Still). intro InTail. apply NoAck. now right.
  Qed.

  Theorem exact_scope_keeps_its_pins_until_its_ack s events after id x :
    execution s events after -> scope_at s id = Some x -> live x -> ~ In (Ack id) events ->
    exists later, scope_at after id = Some later /\ live later /\ captured later = captured x /\
      forall g, In g (pins (captured x)) -> held after g.
  Proof.
    intros Run At Live NoAck.
    destruct (execution_without_own_ack_retains_live_scope _ _ _ _ _ Run At Live NoAck)
      as (later & Endpoint & Alive).
    destruct (execution_preserves_captured_authority _ _ _ _ _ Run At)
      as (declared & AtEnd & Exact & _).
    assert (declared = later) by congruence. subst declared.
    exists later. split; [exact Endpoint|]. split; [exact Alive|]. split; [exact Exact|].
    intros g Pin. exists id, later. now rewrite Exact.
  Qed.

  Corollary live_child_blocks_parent_ack s parent after child x :
    scope_at s child = Some x -> hd_error (ancestors x) = Some parent -> live x ->
    ~ step s (Ack parent) after.
  Proof.
    intros At Parent Live Step.
    destruct (acknowledgment_requires_real_settlement _ _ _ Step) as (_ & Children & _).
    exact (Live (Children child x At Parent)).
  Qed.

  Lemma updated_existing_scope_preserves_domain s id prior changed :
    scope_at s id = Some prior ->
    forall query, (exists x, scope_at (set_scope s id changed) query = Some x) <->
      (exists x, scope_at s query = Some x).
  Proof.
    intros Located query. destruct (Nat.eq_dec id query) as [-> | Other].
    - rewrite set_scope_same, Located. split; intros _; [now exists prior|now exists changed].
    - now rewrite set_scope_other.
  Qed.

  Definition finite_scope_domain s :=
    forall id, (exists x, scope_at s id = Some x) <-> id < next_id s.

  Lemma allocated_scope_adds_exactly_next_id s x :
    finite_scope_domain s -> finite_scope_domain (allocate s x).
  Proof.
    intros Domain id. destruct (Nat.eq_dec id (next_id s)) as [->|Other].
    - split.
      + intros _. cbn [allocate next_id]. lia.
      + intros _. exists x. apply allocated_at.
    - cbn [allocate scope_at next_id]. rewrite set_scope_other by congruence.
      unfold finite_scope_domain in Domain. rewrite (Domain id). lia.
  Qed.

  Lemma step_preserves_finite_scope_domain s event after :
    step s event after -> finite_scope_domain s -> finite_scope_domain after.
  Proof.
    intros Step Domain. destruct Step; try exact Domain; try now apply allocated_scope_adds_exactly_next_id.
    all: unfold finite_scope_domain in *; intro query;
      match goal with |- context [next_id (set_scope ?base ?actor ?replacement)] =>
        change (next_id (set_scope base actor replacement)) with (next_id base)
      end.
    all: erewrite updated_existing_scope_preserves_domain; [apply Domain|eassumption].
  Qed.

  Theorem reachable_has_exact_finite_scope_domain events after :
    execution initial events after -> finite_scope_domain after.
  Proof.
    assert (Preserve : forall s events after, execution s events after ->
      finite_scope_domain s -> finite_scope_domain after).
    { induction 1 as [s|s event mid rest final Step _ IH]; intro Domain; [exact Domain|].
      apply IH. eapply step_preserves_finite_scope_domain; eassumption. }
    intro Run. eapply Preserve; [exact Run|].
    intros id. split; [intros (x & Impossible); discriminate|cbn [initial next_id]; lia].
  Qed.

End InvocationAdmission.

Section Examples.
  Local Definition demo_view : @Snapshot nat nat nat := capture 0 [(7, 1)] [] [19].
  Local Definition demo_dispatch (_ : @State nat nat nat) (_ : option nat) (_ : unit) := Some demo_view.
  Local Definition ready (_ : @State nat nat nat) (_ : nat) : Prop := True.
  Local Notation DemoStep := (@step nat nat nat unit Nat.eq_dec demo_dispatch ready ready).
  Local Notation DemoRun := (@execution nat nat nat unit Nat.eq_dec demo_dispatch ready ready).
  Local Definition at_phase (s : @State nat nat nat) := set_generation Nat.eq_dec s.
  Local Definition empty : @State nat nat nat := initial.
  Local Definition published := at_phase (at_phase empty 0 Accepting) 1 Accepting.
  Local Definition parent_scope := make_scope demo_view [].
  Local Definition child_scope := make_scope demo_view [0].
  Local Definition admitted := allocate published parent_scope.
  Local Definition closing := at_phase admitted 1 Closing.
  Local Definition paired := allocate closing child_scope.
  Local Definition cancelled := set_scope paired 0 (with_revocation parent_scope).
  Local Definition parent_finished :=
    set_scope paired 0 (with_phase parent_scope Finishing).
  Local Definition both_finished :=
    set_scope parent_finished 1 (with_phase child_scope Finishing).
  Local Definition child_acknowledged :=
    set_scope both_finished 1 (with_phase child_scope Acknowledged).
  Local Definition both_acknowledged :=
    set_scope child_acknowledged 0 (with_phase parent_scope Acknowledged).
  Local Definition released := at_phase both_acknowledged 1 Released.

  Example close_permits_inherited_subscope :
    DemoRun empty [Publish 0; Publish 1; Admit None tt; Close 1; Delegate 0] paired.
  Proof.
    eapply exec_cons; [apply publish; reflexivity|].
    eapply exec_cons; [apply publish; reflexivity|].
    eapply exec_cons.
    { eapply admit; [constructor|reflexivity| | |reflexivity].
      - unfold valid_view. cbn [demo_view providers map]. constructor; [cbn; tauto|constructor].
      - cbn [pins demo_view owner providers extra_pins app map].
        repeat constructor. }
    eapply exec_cons; [apply close; reflexivity|].
    eapply exec_cons; [|constructor]. eapply delegate with (x := parent_scope); [reflexivity| |reflexivity].
    unfold may_enter. split; [reflexivity|]. split; [reflexivity|constructor].
  Qed.

  Example close_rejects_fresh_dispatch_to_same_snapshot after :
    ~ DemoStep closing (Admit (Some 0) tt) after.
  Proof.
    eapply fresh_admission_rejects_nonaccepting_pin with (view := demo_view) (gen := 1).
    - reflexivity.
    - cbn [pins demo_view owner providers extra_pins map app In]. auto.
    - discriminate.
  Qed.

  Example revoking_parent_blocks_child_delegation after :
    DemoStep paired (Revoke 0) cancelled /\ ~ DemoStep cancelled (Delegate 1) after.
  Proof.
    split.
    - eapply revoke; [reflexivity|unfold live; discriminate|reflexivity].
    - destruct (@revocation_blocks_nested_admission_and_delegation nat nat nat unit
        Nat.eq_dec demo_dispatch ready ready cancelled 1 child_scope 0) as [_ Block].
      + reflexivity.
      + right. cbn [child_scope make_scope ancestors In]. auto.
      + exists (with_revocation parent_scope). auto.
      + exact (Block after).
  Qed.

  Example body_end_still_cannot_ack_past_live_child after :
    ~ DemoStep parent_finished (Ack 0) after.
  Proof.
    eapply live_child_blocks_parent_ack with (child := 1) (x := child_scope);
      [reflexivity|reflexivity|unfold live; discriminate].
  Qed.

  Example drained_child_then_parent_permits_release :
    DemoRun paired [BodyEnd 0; BodyEnd 1; Ack 1; Ack 0; Release 1] released.
  Proof.
    eapply exec_cons; [eapply body_end; reflexivity|].
    eapply exec_cons; [eapply body_end; reflexivity|].
    eapply exec_cons.
    { eapply acknowledge; [reflexivity|reflexivity|exact I|].
      intros [|[|id]] x At Parent; try discriminate.
      - injection At as <-. discriminate Parent.
      - injection At as <-. discriminate Parent. }
    eapply exec_cons.
    { eapply acknowledge; [reflexivity|reflexivity|exact I|].
      intros [|[|id]] x At Parent; try discriminate.
      - injection At as <-. discriminate Parent.
      - now injection At as <-. }
    eapply exec_cons; [|constructor]. apply release; [reflexivity|exact I|].
    intros ([|[|id]] & x & At & Live & _); try discriminate;
      apply Live; now injection At as <-.
  Qed.
End Examples.

Print Assumptions admitted_snapshot_pins_atomically.
Print Assumptions fresh_admission_rejects_nonaccepting_pin.
Print Assumptions delegated_scope_inherits_exact_authority.
Print Assumptions close_retains_live_holds.
Print Assumptions revoke_retains_live_holds.
Print Assumptions revocation_blocks_nested_admission_and_delegation.
Print Assumptions acknowledgment_requires_real_settlement.
Print Assumptions live_child_blocks_parent_ack.
Print Assumptions release_requires_no_live_pin.
Print Assumptions exact_scope_keeps_its_pins_until_its_ack.
Print Assumptions execution_preserves_captured_authority.
Print Assumptions reachable_pins_never_absent_or_released.
Print Assumptions reachable_has_exact_finite_scope_domain.
