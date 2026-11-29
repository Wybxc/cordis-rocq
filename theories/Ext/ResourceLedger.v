(** * Ownership of asynchronous resource acquisitions

    Each reservation owns one stable ordinal before the worker may settle.
    Closing keeps earlier ordinals valid and forbids new reservations.
    The enclosing lifetime supplies authority to reserve or claim cleanup,
    and chooses a cleanup order. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Import ListNotations.

Inductive Phase := Awaiting | Owned | Releasing | Refused | Released | Leaked.

Definition phase_eq_dec (a b : Phase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition terminal (p : Phase) : bool :=
  match p with Refused | Released | Leaked => true | _ => false end.

Definition rank (p : Phase) : nat :=
  match p with Awaiting => 0 | Owned => 1 | Releasing => 2 | _ => 3 end.

Definition outcome (leaked : bool) := if leaked then Leaked else Released.

Section Ledger.
  Context {Subject : Type}.

  Record Ledger := ledger {
    sealed : bool;
    tickets : list (Subject * Phase)
  }.

  Inductive Event :=
  | Reserve (ticket : nat) (subject : Subject)
  | Seal
  | AcquireOK (ticket : nat)
  | AcquireFailed (ticket : nat)
  | StartRelease (ticket : nat)
  | FinishRelease (ticket : nat) (leaked : bool).

  Definition initial := ledger false [].
  Definition slot l ticket := nth_error (tickets l) ticket.

  Fixpoint replace_at {A} (i : nat) (value : A) (rows : list A) : list A :=
    match i, rows with
    | _, [] => []
    | 0, _ :: rest => value :: rest
    | S j, row :: rest => row :: replace_at j value rest
    end.

  Definition reserve l subject := ledger false (tickets l ++ [(subject, Awaiting)]).
  Definition seal l := ledger true (tickets l).
  Definition advance l ticket subject p :=
    ledger (sealed l) (replace_at ticket (subject, p) (tickets l)).

  Definition change (event : Event) : option (nat * Phase * Phase) :=
    match event with
    | AcquireOK t => Some (t, Awaiting, Owned)
    | AcquireFailed t => Some (t, Awaiting, Refused)
    | StartRelease t => Some (t, Owned, Releasing)
    | FinishRelease t leaked => Some (t, Releasing, outcome leaked)
    | Reserve _ _ | Seal => None
    end.

  Inductive step : Ledger -> Event -> Ledger -> Prop :=
  | reserve_step l subject :
      sealed l = false ->
      step l (Reserve (length (tickets l)) subject) (reserve l subject)
  | seal_step l :
      sealed l = false -> step l Seal (seal l)
  | advance_step l event ticket subject old new :
      change event = Some (ticket, old, new) ->
      slot l ticket = Some (subject, old) ->
      step l event (advance l ticket subject new).

  Definition next l event :=
    match change event with
    | Some (ticket, old, new) =>
        match slot l ticket with
        | Some (subject, found) =>
            if phase_eq_dec found old then Some (advance l ticket subject new) else None
        | None => None
        end
    | None =>
        if sealed l then None
        else match event with
             | Reserve ticket subject =>
                 if ticket =? length (tickets l) then Some (reserve l subject) else None
             | Seal => Some (seal l)
             | _ => None
             end
    end.

  Theorem next_spec l event after : next l event = Some after <-> step l event after.
  Proof.
    split.
    - unfold next. destruct (change event) as [[[ticket old] new]|] eqn:Change.
      + destruct (slot l ticket) as [[subject found]|] eqn:Slot; [|discriminate].
        destruct (phase_eq_dec found old) as [-> | Different]; [|discriminate].
        intros [= <-]. eapply advance_step; eassumption.
      + destruct (sealed l) eqn:Closed; [discriminate|].
        destruct event; try discriminate.
        * destruct (ticket =? length (tickets l)) eqn:Fresh; [|discriminate].
          apply Nat.eqb_eq in Fresh as ->. intros [= <-]. now constructor.
        * intros [= <-]. now constructor.
    - intro Step. destruct Step as [l subject Open|l Open|l event t subject old new Change Slot].
      + unfold next. cbn [change]. now rewrite Open, Nat.eqb_refl.
      + unfold next. cbn [change]. now rewrite Open.
      + unfold next. rewrite Change, Slot.
        destruct (phase_eq_dec old old); congruence.
  Qed.

  Inductive execution : Ledger -> list Event -> Ledger -> Prop :=
  | exec_empty l : execution l [] l
  | exec_step l event middle suffix after :
      step l event middle -> execution middle suffix after ->
      execution l (event :: suffix) after.

  Fixpoint run l events :=
    match events with
    | [] => Some l
    | event :: suffix =>
        match next l event with Some middle => run middle suffix | None => None end
    end.

  Theorem run_spec l events after : run l events = Some after <-> execution l events after.
  Proof.
    split.
    - revert l. induction events as [|event suffix IH]; intros l Run; cbn [run] in Run.
      + now injection Run as <-; constructor.
      + destruct (next l event) as [middle|] eqn:Step; [|discriminate].
        apply (exec_step l event middle suffix after); [now apply next_spec|now apply IH].
    - induction 1 as [l|l event mid suffix after Step _ IH]; [reflexivity|].
      cbn [run]. apply next_spec in Step. now rewrite Step.
  Qed.

  Lemma lookup_replace_same {A} (rows : list A) i prior value :
    nth_error rows i = Some prior -> nth_error (replace_at i value rows) i = Some value.
  Proof.
    revert rows. induction i; intros [|head rest] At; cbn in *; auto; discriminate.
  Qed.

  Lemma lookup_replace_other {A} (rows : list A) i j value :
    i <> j -> nth_error (replace_at i value rows) j = nth_error rows j.
  Proof.
    revert rows j. induction i; intros [|head rest] [|j] Distinct; cbn; auto.
    - contradiction.
  Qed.

  Lemma looked_up_ticket_survives_reserve l subject t entry :
    slot l t = Some entry -> slot (reserve l subject) t = Some entry.
  Proof.
    unfold slot, reserve. cbn [tickets]. intro At. rewrite nth_error_app1; [exact At|].
    apply nth_error_Some. congruence.
  Qed.

  Theorem reservation_allocates_fresh_awaiting_ticket l t subject after :
    step l (Reserve t subject) after ->
    sealed l = false /\ t = length (tickets l) /\ slot l t = None /\
    slot after t = Some (subject, Awaiting).
  Proof.
    intro Step. inversion Step; subst; cbn [change] in *; try discriminate.
    repeat split; try assumption.
    - unfold slot. apply nth_error_None. reflexivity.
    - unfold slot. cbn [reserve tickets]. rewrite nth_error_app2 by reflexivity.
      now rewrite Nat.sub_diag.
  Qed.

  Theorem sealing_preserves_allocated_tickets l after :
    step l Seal after -> sealed after = true /\ tickets after = tickets l.
  Proof. inversion 1; subst; cbn [change] in *; try discriminate. split; reflexivity. Qed.

  Lemma sealed_stays_sealed l event after :
    step l event after -> sealed l = true -> sealed after = true.
  Proof. destruct 1; cbn [seal advance sealed]; congruence. Qed.

  Theorem sealed_execution_cannot_reserve l events after :
    sealed l = true -> execution l events after ->
    sealed after = true /\ Forall (fun event => forall t subject, event <> Reserve t subject) events.
  Proof.
    intros Closed Run. induction Run as [l|l event mid suffix after Step _ IH].
    - split; [exact Closed|constructor].
    - assert (Mid : sealed mid = true) by (eapply sealed_stays_sealed; eassumption).
      destruct (IH Mid) as [Done Rest].
      split; [exact Done|]. constructor; [|exact Rest]. intros t subject Same. subst event.
      apply reservation_allocates_fresh_awaiting_ticket in Step as [Open _]. congruence.
  Qed.

  Definition changed_phase event ticket prior :=
    match change event with Some (t, _, new) => if t =? ticket then new else prior | None => prior end.

  Lemma step_updates_exact_slot l event after ticket subject prior :
    step l event after -> slot l ticket = Some (subject, prior) ->
    slot after ticket = Some (subject, changed_phase event ticket prior).
  Proof.
    intros Step At. destruct Step as [l who Open|l Open|l event t who old new Change Source].
    - cbn [changed_phase change]. now apply looked_up_ticket_survives_reserve.
    - exact At.
    - unfold changed_phase. rewrite Change. destruct (t =? ticket) eqn:Same.
      + apply Nat.eqb_eq in Same as ->. rewrite At in Source. inversion Source; subst.
        unfold slot, advance. cbn [tickets]. eapply lookup_replace_same; eassumption.
      + apply Nat.eqb_neq in Same. unfold slot, advance. cbn [tickets]. now rewrite lookup_replace_other.
  Qed.

  Lemma step_change_source l event after ticket prior new :
    step l event after -> change event = Some (ticket, prior, new) ->
    exists subject, slot l ticket = Some (subject, prior).
  Proof.
    intros Step Target. destruct Step as [l who Open|l Open|l event t who old fresh Known At];
      cbn [change] in Target; try discriminate.
    rewrite Known in Target. inversion Target; subst. now exists who.
  Qed.

  Lemma proper_change_increases_rank event ticket old new :
    change event = Some (ticket, old, new) -> rank old < rank new.
  Proof.
    destruct event; cbn [change]; try discriminate; intros [= <- <- <-];
      try destruct leaked; cbn [rank outcome]; lia.
  Qed.

  Theorem execution_preserves_ticket_subject_and_rank l events after ticket subject prior :
    execution l events after -> slot l ticket = Some (subject, prior) ->
    exists p, slot after ticket = Some (subject, p) /\ rank prior <= rank p.
  Proof.
    intros Run At. revert prior At. induction Run as [l|l event mid suffix after Step _ IH]; intros prior At.
    - now exists prior.
    - pose proof (step_updates_exact_slot _ _ _ _ _ _ Step At) as Mid.
      destruct (IH _ Mid) as (p & After & Later). exists p. split; [exact After|].
      eapply Nat.le_trans; [|exact Later].
      unfold changed_phase. destruct (change event) as [[[t old] new]|] eqn:Change; [|lia].
      destruct (t =? ticket) eqn:Same; [|lia]. apply Nat.eqb_eq in Same as ->.
      destruct (step_change_source _ _ _ _ _ _ Step Change) as (who & Source).
      rewrite At in Source. injection Source as _ <-.
      pose proof (proper_change_increases_rank _ _ _ _ Change). lia.
  Qed.

  Definition drained l :=
    sealed l = true /\ Forall (fun entry => terminal (snd entry) = true) (tickets l).
  Definition drainedb l := sealed l && forallb (fun entry => terminal (snd entry)) (tickets l).

  Lemma drainedb_spec l : drainedb l = true <-> drained l.
  Proof. unfold drainedb, drained. now rewrite andb_true_iff, forallb_forall, Forall_forall. Qed.

  Lemma drained_ticket_is_terminal l t subject p :
    drained l -> slot l t = Some (subject, p) -> terminal p = true.
  Proof.
    intros [_ Terminal] At. apply Forall_forall with (x := (subject, p)) in Terminal; [exact Terminal|].
    now apply nth_error_In in At.
  Qed.

  Theorem drained_is_absorbing l event : drained l -> next l event = None.
  Proof.
    intros Drained. destruct (next l event) as [after|] eqn:Next; [exfalso|reflexivity].
    apply next_spec in Next. destruct Next as [l subject Open|l Open|l event t subject prior p Change At];
      try solve [destruct Drained; congruence].
    pose proof (drained_ticket_is_terminal _ _ _ _ Drained At) as Terminal.
    pose proof (proper_change_increases_rank _ _ _ _ Change) as Increases.
    destruct prior, p; cbn [terminal rank] in *; congruence || lia.
  Qed.

  Theorem admitted_acquisition_resolves_reserved_ticket l after t :
    step l (AcquireOK t) after ->
    exists subject, slot l t = Some (subject, Awaiting) /\ slot after t = Some (subject, Owned).
  Proof.
    intro Step. destruct (step_change_source _ _ _ _ _ _ Step eq_refl) as (subject & Source).
    exists subject. split; [exact Source|].
    pose proof (step_updates_exact_slot _ _ _ _ _ _ Step Source) as Next.
    cbn [changed_phase change] in Next. now rewrite Nat.eqb_refl in Next.
  Qed.

  Theorem sealed_pending_acquisition_can_succeed_and_claim_cleanup l t subject :
    sealed l = true -> slot l t = Some (subject, Awaiting) ->
    exists acquired claimed,
      step l (AcquireOK t) acquired /\ step acquired (StartRelease t) claimed /\
      sealed acquired = true /\ sealed claimed = true /\
      slot claimed t = Some (subject, Releasing).
  Proof.
    intros Closed At. eexists (advance l t subject Owned).
    assert (OwnedSlot : slot (advance l t subject Owned) t = Some (subject, Owned)).
    { unfold slot, advance. cbn [tickets]. eapply lookup_replace_same; eassumption. }
    eexists (advance (advance l t subject Owned) t subject Releasing).
    repeat split; try exact Closed.
    - econstructor; [reflexivity|exact At].
    - econstructor; [reflexivity|exact OwnedSlot].
    - unfold slot, advance. cbn [tickets]. eapply lookup_replace_same; eassumption.
  Qed.
  Lemma trace_cannot_reuse_earlier_source l events after ticket subject current event prior new :
    execution l events after -> slot l ticket = Some (subject, current) ->
    change event = Some (ticket, prior, new) -> rank prior < rank current ->
    ~ In event events.
  Proof.
    intros Run At Change Beyond. revert current At Beyond.
    induction Run as [l|l action mid suffix after Step _ IH]; intros current At Beyond; [cbn [In]; tauto|].
    cbn [In]. intros [Head|Tail].
    - subst action. destruct (step_change_source _ _ _ _ _ _ Step Change) as (owner & From).
      rewrite At in From. injection From as _ Same. subst current. lia.
    - assert (One : execution l [action] mid) by (eapply exec_step; [exact Step|constructor]).
      destruct (execution_preserves_ticket_subject_and_rank _ _ _ _ _ _ One At) as (p & Next & Progress).
      exact (IH _ Next ltac:(lia) Tail).
  Qed.

  Theorem claiming_release_is_one_shot l claimed events after ticket :
    step l (StartRelease ticket) claimed -> execution claimed events after ->
    ~ In (StartRelease ticket) events.
  Proof.
    intros Claim Run.
    destruct (step_change_source _ _ _ _ _ _ Claim eq_refl) as (subject & OwnedSlot).
    pose proof (step_updates_exact_slot _ _ _ _ _ _ Claim OwnedSlot) as ReleasingSlot.
    cbn [changed_phase change] in ReleasingSlot. rewrite Nat.eqb_refl in ReleasingSlot.
    eapply trace_cannot_reuse_earlier_source; [exact Run|exact ReleasingSlot|reflexivity|].
    cbn [rank]. lia.
  Qed.

  Lemma distinct_step_frames_owned_slot l event after ticket subject :
    step l event after -> slot l ticket = Some (subject, Owned) ->
    event <> StartRelease ticket -> slot after ticket = Some (subject, Owned).
  Proof.
    intros Step At Other.
    pose proof (step_updates_exact_slot _ _ _ _ _ _ Step At) as Updated.
    unfold changed_phase in Updated.
    destruct (change event) as [[[t old] new]|] eqn:Change; [|exact Updated].
    destruct (t =? ticket) eqn:Same; [|exact Updated]. apply Nat.eqb_eq in Same as ->.
    destruct (step_change_source _ _ _ _ _ _ Step Change) as (owner & Source).
    rewrite At in Source. injection Source as _ <-.
    exfalso. apply Other.
    destruct event; cbn [change] in Change; try discriminate. now injection Change as -> _.
  Qed.

  Lemma claim_at_dec ticket event : {event = StartRelease ticket} + {event <> StartRelease ticket}.
  Proof. destruct event; try (right; discriminate). destruct (Nat.eq_dec ticket0 ticket); subst; auto; right; congruence. Defined.

  Theorem drained_owned_ticket_has_one_claim l events after ticket subject :
    execution l events after -> slot l ticket = Some (subject, Owned) -> drained after ->
    exists prefix suffix,
      events = prefix ++ StartRelease ticket :: suffix /\
      ~ In (StartRelease ticket) prefix /\ ~ In (StartRelease ticket) suffix.
  Proof.
    intros Run At Done. induction Run as [l|l event mid suffix after Step Rest IH].
    - pose proof (drained_ticket_is_terminal _ _ _ _ Done At) as Invalid. discriminate.
    - destruct (claim_at_dec ticket event) as [-> | Other].
      + exists [], suffix. cbn [app In]. repeat split; try tauto.
        exact (claiming_release_is_one_shot _ _ _ _ _ Step Rest).
      + pose proof (distinct_step_frames_owned_slot _ _ _ _ _ Step At Other) as Mid.
        destruct (IH Mid Done) as (prefix & tail & -> & Earlier & Later).
        exists (event :: prefix), tail. cbn [app In]. repeat split; intuition congruence.
  Qed.

  Definition outcome_for ticket event : list bool :=
    match event with FinishRelease t leaked => if t =? ticket then [leaked] else [] | _ => [] end.
  Definition outcomes ticket events := flat_map (outcome_for ticket) events.

  Lemma terminal_ticket_stays_and_emits_no_outcome l events after ticket subject p :
    execution l events after -> terminal p = true -> slot l ticket = Some (subject, p) ->
    slot after ticket = Some (subject, p) /\ outcomes ticket events = [].
  Proof.
    intros Run Terminal At. induction Run as [l|l event mid suffix after Step _ IH]; [now split|].
    assert (Different : forall old new, change event <> Some (ticket, old, new)).
    { intros old new Change.
      destruct (step_change_source _ _ _ _ _ _ Step Change) as (owner & From).
      rewrite At in From. injection From as _ <-.
      pose proof (proper_change_increases_rank _ _ _ _ Change) as Progress.
      destruct p, new; cbn [terminal rank] in *; congruence || lia. }
    assert (Unchanged : changed_phase event ticket p = p).
    { unfold changed_phase. destruct (change event) as [[[t old] new]|] eqn:Change; [|reflexivity].
      destruct (t =? ticket) eqn:Same; [|reflexivity].
      apply Nat.eqb_eq in Same as ->. exfalso. exact (Different old new eq_refl). }
    assert (NoReceipt : outcome_for ticket event = []).
    { destruct event; cbn [outcome_for]; try reflexivity.
      destruct (ticket0 =? ticket) eqn:Same; [|reflexivity].
      apply Nat.eqb_eq in Same as ->. exfalso. exact (Different Releasing (outcome leaked) eq_refl). }
    pose proof (step_updates_exact_slot _ _ _ _ _ _ Step At) as Stayed.
    rewrite Unchanged in Stayed. destruct (IH Stayed) as [Final Nothing].
    split; [exact Final|]. unfold outcomes in *. cbn [flat_map]. now rewrite NoReceipt, Nothing.
  Qed.

  Definition release_pending p := p = Owned \/ p = Releasing.

  Lemma release_pending_step_or_outcome l event after ticket subject p :
    step l event after -> slot l ticket = Some (subject, p) -> release_pending p ->
    (outcome_for ticket event = [] /\
      exists q, slot after ticket = Some (subject, q) /\ release_pending q) \/
    (exists leaked, outcome_for ticket event = [leaked] /\
      slot after ticket = Some (subject, outcome leaked)).
  Proof.
    intros Step At Pending.
    pose proof (step_updates_exact_slot _ _ _ _ _ _ Step At) as Updated.
    destruct event as [reserved who| |succeeded|failed|claimed|finished leaked];
      cbn [outcome_for changed_phase change] in Updated |- *;
      try solve [left; split; [reflexivity|now exists p]].
    - destruct (succeeded =? ticket) eqn:Same; [|left; split; [reflexivity|now exists p]].
      apply Nat.eqb_eq in Same as ->.
      destruct (step_change_source _ _ _ _ _ _ Step eq_refl) as (owner & From).
      rewrite At in From. destruct Pending as [->| ->]; discriminate.
    - destruct (failed =? ticket) eqn:Same; [|left; split; [reflexivity|now exists p]].
      apply Nat.eqb_eq in Same as ->.
      destruct (step_change_source _ _ _ _ _ _ Step eq_refl) as (owner & From).
      rewrite At in From. destruct Pending as [->| ->]; discriminate.
    - left. split; [reflexivity|].
      destruct (claimed =? ticket); [exists Releasing; split; [exact Updated|now right]|now exists p].
    - destruct (finished =? ticket).
      + right. now exists leaked.
      + left. split; [reflexivity|now exists p].
  Qed.

  Theorem drained_execution_records_exactly_one_outcome l events after ticket subject p :
    execution l events after -> slot l ticket = Some (subject, p) ->
    release_pending p -> drained after ->
    exists leaked, outcomes ticket events = [leaked] /\
      slot after ticket = Some (subject, outcome leaked).
  Proof.
    intros Run At Pending Drained. revert p At Pending.
    induction Run as [l|l event mid suffix after Step Rest IH]; intros p At Pending.
    - pose proof (drained_ticket_is_terminal _ _ _ _ Drained At) as Terminal.
      destruct Pending as [->| ->]; discriminate.
    - destruct (release_pending_step_or_outcome _ _ _ _ _ _ Step At Pending)
        as [(NoReceipt & q & Mid & Still)|(leaked & Receipt & Mid)].
      + destruct (IH Drained q Mid Still) as (leaked & Tail & Final).
        exists leaked. split; [|exact Final]. unfold outcomes in *. cbn [flat_map].
        now rewrite NoReceipt, Tail.
      + assert (Terminal : terminal (outcome leaked) = true) by (now destruct leaked).
        destruct (terminal_ticket_stays_and_emits_no_outcome _ _ _ _ _ _ Rest Terminal Mid)
          as [Final Nothing].
        exists leaked. split; [|exact Final]. unfold outcomes in *. cbn [flat_map].
        now rewrite Receipt, Nothing.
  Qed.

  Corollary late_acquired_ticket_drains_with_exactly_one_outcome
      l ticket acquired events after :
    sealed l = true -> step l (AcquireOK ticket) acquired ->
    execution acquired events after -> drained after ->
    exists subject leaked, slot l ticket = Some (subject, Awaiting) /\
      outcomes ticket events = [leaked] /\ slot after ticket = Some (subject, outcome leaked).
  Proof.
    intros Closed Acquire Rest Done.
    destruct (admitted_acquisition_resolves_reserved_ticket _ _ _ Acquire) as (subject & Before & After).
    destruct (drained_execution_records_exactly_one_outcome _ _ _ _ _ _
      Rest After (or_introl eq_refl) Done) as (leaked & Receipts & Final).
    now exists subject, leaked.
  Qed.
End Ledger.

Section Examples.
  Local Definition observed (events : list (@Event nat)) :=
    option_map (fun final => (drainedb final, tickets final)) (run initial events).

  Example late_success_after_sealing_is_compensated :
    observed [Reserve 0 17; Seal; AcquireOK 0; StartRelease 0; FinishRelease 0 true] =
      Some (true, [(17, Leaked)]).
  Proof. reflexivity. Qed.

  Example pending_acquisition_is_not_a_drained_ledger :
    observed [Reserve 0 17; Seal] = Some (false, [(17, Awaiting)]).
  Proof. reflexivity. Qed.

  Example no_new_reservation_after_sealing :
    observed [Reserve 0 17; Seal; Reserve 1 19] = None.
  Proof. reflexivity. Qed.

  Example no_cleanup_receipt_without_claim :
    observed [Reserve 0 17; Seal; AcquireOK 0; FinishRelease 0 false] = None.
  Proof. reflexivity. Qed.
End Examples.

Print Assumptions next_spec.
Print Assumptions run_spec.
Print Assumptions reservation_allocates_fresh_awaiting_ticket.
Print Assumptions sealed_execution_cannot_reserve.
Print Assumptions execution_preserves_ticket_subject_and_rank.
Print Assumptions drained_is_absorbing.
Print Assumptions sealed_pending_acquisition_can_succeed_and_claim_cleanup.
Print Assumptions claiming_release_is_one_shot.
Print Assumptions late_acquired_ticket_drains_with_exactly_one_outcome.
Print Assumptions drained_owned_ticket_has_one_claim.
