(** * Optional dependencies and failures scoped to the attempted view

    A loading fiber tests the capture it has already committed. A failed
    fiber instead tests the complete capture it would choose at its next
    Begin. These are different queries when optional presence has changed.

    This module uses the native optional calculus for every transition.
    It supplies a comparison of full views, explicit program-failure
    classification, and a view-sensitive reset. Termination and confluence
    of the combined calculus are separate proof obligations. *)
From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Service Calculus Preservation Ext.Optional Ext.OptProgress Ext.OptTermination.
From CordisErr Require Import ViewFail Superseded.
Import ListNotations.

Section OptionalViewFail.
  Context {K C : Type} (K_eq_dec : forall a b : K, {a = b} + {a <> b}).
  Context (Σ : Service) (table : C -> @Optional.XComponent K Σ C).

  Local Notation Component := (@Optional.C' K C).
  Local Notation State := (@State K Σ Component).
  Local Notation Fiber := (@Fiber K Σ Component).
  Local Notation View := (@View K).
  Local Notation VState := (@ViewFail.VState K Σ Component).
  Local Notation program := (Optional.prog' K_eq_dec Σ table).
  Local Notation xstep := (Optional.xstep K_eq_dec Σ table).
  Local Notation recomp := (Optional.recomp Σ table).
  Local Notation fresh := (Optional.fresh K_eq_dec Σ table).
  Local Notation current := (Optional.xtarget K_eq_dec Σ table).
  Local Notation prospective := (OptTermination.bt K_eq_dec Σ table).
  Local Notation target_is := (Calculus.target_is K_eq_dec Σ program).
  Local Notation vcore := (ViewFail.vcore Σ).
  Local Notation fview := (ViewFail.fview Σ).

  Definition view_matches (target : option View) (captured : View) : bool :=
    match target with
    | Some selected => if view_eq_dec K_eq_dec captured selected then true else false
    | None => false
    end.

  Lemma view_matches_spec target captured :
    view_matches target captured = true <-> target = Some captured.
  Proof.
    unfold view_matches. destruct target as [selected|]; [|split; discriminate].
    destruct (view_eq_dec K_eq_dec captured selected) as [<-|Different].
    - intuition.
    - split; [discriminate|intros [= Same]; congruence].
  Qed.

  (** On a loading attempt, both the optional presence choice and the PIDs
      of the resolved bindings have to agree. *)
  Theorem current_capture_checks_presence_and_pids γ n f captured :
    fibers Σ γ n = Some f ->
    view_matches (current γ n) captured = fresh γ f && target_is γ n captured.
  Proof.
    intros Actor. unfold Optional.xtarget; rewrite Actor.
    destruct (fresh γ f); reflexivity.
  Qed.

  (** Resolve an explicit terminal [PFail]. Obsolete attempts use the
      existing diversion, preserving the capture and undo journal. *)
  Definition settle_program_failure (γ : State) (n : nat) : option State :=
    match fibers Σ γ n with
    | Some f =>
        match life Σ f with
        | Loading _ PFail _ captured =>
            xstep γ (if view_matches (current γ n) captured then LStep n else LDivert n)
        | _ => None
        end
    | None => None
    end.

  Theorem program_failure_marks_only_the_current_capture γ n f acc captured :
    fibers Σ γ n = Some f ->
    life Σ f = Loading Σ PFail acc captured ->
    settle_program_failure γ n =
    Some (set_life Σ γ n f (Unloading Σ acc captured
      (if view_matches (current γ n) captured then Some EUser else None))).
  Proof.
    intros Actor Body.
    unfold settle_program_failure. rewrite Actor, Body.
    rewrite current_capture_checks_presence_and_pids with (f := f) by exact Actor.
    destruct (fresh γ f) eqn:Freshed.
    - cbn [andb]. destruct (target_is γ n captured) eqn:Target;
        cbn [Optional.xstep]; rewrite Actor, Freshed; cbn [Calculus.step];
        rewrite Actor, Body; cbn [Calculus.may_step Calculus.load_step];
        now rewrite ?Target.
    - cbn [andb Optional.xstep]. now rewrite Actor, Freshed, Body.
  Qed.

  Corollary program_failure_preserves_optional_wellformedness (γ after : State) n :
    Preservation.WF K_eq_dec Σ program γ ->
    settle_program_failure γ n = Some after ->
    Preservation.WF K_eq_dec Σ program after.
  Proof.
    intros Well Accepted.
    unfold settle_program_failure in Accepted.
    destruct (fibers Σ γ n) as [actor|]; [|discriminate].
    destruct (life Σ actor) as [|pending acc captured| |]; try discriminate.
    destruct pending; try discriminate.
    eapply Optional.xpreservation; eassumption.
  Qed.

  Theorem program_failure_agrees_with_superseded_at_fixed_presence γ n f acc captured :
    fibers Σ γ n = Some f ->
    life Σ f = Loading Σ PFail acc captured ->
    fresh γ f = true ->
    settle_program_failure γ n = Superseded.sstep K_eq_dec Σ program γ (LStep n).
  Proof.
    intros Actor Body Fresh.
    rewrite (program_failure_marks_only_the_current_capture _ _ _ _ _ Actor Body).
    rewrite current_capture_checks_presence_and_pids with (f := f) by exact Actor.
    rewrite Fresh. cbn [Superseded.sstep]. rewrite Actor, Body.
    cbn [andb Calculus.may_step Calculus.load_step].
    destruct (target_is γ n captured); [reflexivity|].
    unfold Superseded.failed_at. now rewrite fibers_set_life, Nat.eqb_refl.
  Qed.

  (** Clear a failed actor's error through Optional's own reset. Choosing
      again is left to the next Begin. An unavailable next target can
      invalidate a failure even though it cannot yet enable a Begin. *)
  Definition clear_failure (vs : VState) (n : nat) : option VState :=
    match fview vs n with
    | Some saved =>
        if view_matches (prospective (vcore vs) n) saved then None
        else option_map (fun γ => ViewFail.mkV Σ γ (fview vs)) (xstep (vcore vs) (OReset n))
    | None => None
    end.

  Theorem clear_failure_exact vs n f error saved :
    fibers Σ (vcore vs) n = Some f ->
    life Σ f = Inactive Σ (Some error) ->
    fview vs n = Some saved ->
    clear_failure vs n =
      if view_matches (prospective (vcore vs) n) saved then None
      else Some (ViewFail.mkV Σ (set_life Σ (vcore vs) n f (Inactive Σ None)) (fview vs)).
  Proof.
    intros Actor Failed Saved. unfold clear_failure. rewrite Saved.
    destruct (view_matches _ _); [reflexivity|].
    cbn [Optional.xstep Optional.xlab Calculus.step]. now rewrite Actor, Failed.
  Qed.

  Theorem clear_failure_uses_optional_reset vs n after :
    clear_failure vs n = Some after ->
    xstep (vcore vs) (OReset n) = Some (vcore after) /\ fview after = fview vs /\
    exists saved, fview vs n = Some saved /\ prospective (vcore vs) n <> Some saved.
  Proof.
    unfold clear_failure. destruct (fview vs n) as [saved|] eqn:Saved; [|discriminate].
    destruct (view_matches (prospective (vcore vs) n) saved) eqn:Current; [discriminate|].
    destruct (xstep (vcore vs) (OReset n)) as [next|]; [|discriminate].
    intros [= <-]. split; [reflexivity|]. split; [reflexivity|].
    exists saved. split; [reflexivity|].
    intro Same. apply view_matches_spec in Same. congruence.
  Qed.

  (** The guard agrees with ViewFail on the prospective compilation,
      whereas the native reset leaves that compilation for Begin. *)
  Theorem clear_eligibility_matches_recompiled_viewfail vs n f error saved :
    fibers Σ (vcore vs) n = Some f ->
    life Σ f = Inactive Σ (Some error) ->
    fview vs n = Some saved ->
    (exists after, clear_failure vs n = Some after) <->
    (exists after, ViewFail.vstep K_eq_dec Σ program
      (ViewFail.mkV Σ (recomp (vcore vs) n f) (fview vs)) (ViewFail.VClear n) = Some after).
  Proof.
    intros Actor Failed Saved.
    rewrite (clear_failure_exact _ _ _ _ _ Actor Failed Saved).
    unfold ViewFail.vstep, ViewFail.clearable; cbn [ViewFail.vcore ViewFail.fview].
    rewrite OptProgress.fibers_recomp, Nat.eqb_refl, Saved. cbn [Calculus.life].
    rewrite Failed. unfold target_is.
    rewrite (OptTermination.bt_recomp K_eq_dec Σ table _ _ _ Actor).
    unfold view_matches.
    destruct (prospective (vcore vs) n) as [view|];
      [destruct (view_eq_dec K_eq_dec saved view)|]; cbn [negb].
    all: try solve [split; intros [after Impossible]; discriminate].
    all: cbn [Calculus.step]; rewrite OptProgress.fibers_recomp, Nat.eqb_refl;
      cbn [Calculus.life]; rewrite Failed; split; intros _; eexists; reflexivity.
  Qed.

  Lemma inactive_reset_keeps_visibility (γ : State) n (f : Fiber) error (k : K) :
    fibers Σ γ n = Some f -> life Σ f = Inactive Σ (Some error) ->
    visible Σ (set_life Σ γ n f (Inactive Σ None)) k = visible Σ γ k.
  Proof.
    intros Actor Failed. unfold visible.
    change (binds Σ (set_life Σ γ n f (Inactive Σ None))) with (binds Σ γ).
    destruct (binds Σ γ k) as [binding|]; [|reflexivity].
    rewrite fibers_set_life. destruct (Nat.eqb_spec (owner Σ binding) n) as [->|]; [|reflexivity].
    rewrite Actor, Failed. reflexivity.
  Qed.

  Lemma inactive_reset_keeps_prospective_view γ n f error :
    fibers Σ γ n = Some f -> life Σ f = Inactive Σ (Some error) ->
    prospective (set_life Σ γ n f (Inactive Σ None)) n = prospective γ n.
  Proof.
    intros Actor Failed.
    assert (Visible : forall k, visible Σ (set_life Σ γ n f (Inactive Σ None)) k = visible Σ γ k)
      by (intro k; exact (inactive_reset_keeps_visibility _ _ _ _ _ Actor Failed)).
    assert (Present : forall c, Optional.present Σ table (set_life Σ γ n f (Inactive Σ None)) c =
                                Optional.present Σ table γ c).
    { intro c. unfold Optional.present. apply filter_ext.
      intro k. unfold Optional.is_visible. now rewrite Visible. }
    unfold OptTermination.bt. rewrite fibers_set_life, Nat.eqb_refl, Actor.
    cbn [Calculus.comp Calculus.disposed]. rewrite Present.
    destruct (disposed Σ f); [reflexivity|].
    now apply OptProgress.resolve_ext.
  Qed.

  (** An accepted Begin witnesses the same prospective complete view that
      the clear guard compares against the last unloaded capture. *)
  Theorem optional_begin_commits_prospective_view γ after n :
    xstep γ (LBegin n) = Some after ->
    exists captured f,
      prospective γ n = Some captured /\
      fibers Σ after n = Some f /\ view_of Σ (life Σ f) = captured.
  Proof.
    cbn [Optional.xstep]. destruct (fibers Σ γ n) as [f|] eqn:Actor; [|discriminate].
    destruct (life Σ f) as [[error|]| | |] eqn:Inactive; try discriminate.
    cbn [Calculus.step]. rewrite OptProgress.fibers_recomp, Nat.eqb_refl.
    cbn [Calculus.life]. rewrite Inactive.
    rewrite (OptTermination.bt_recomp K_eq_dec Σ table _ _ _ Actor).
    destruct (prospective γ n) as [view|] eqn:Target; [|discriminate].
    intros [= <-]. rewrite fibers_set_life, Nat.eqb_refl. eexists; eexists.
    repeat split; reflexivity.
  Qed.

  Theorem clear_then_begin_changes_full_capture vs reset after n :
    clear_failure vs n = Some reset ->
    xstep (vcore reset) (LBegin n) = Some after ->
    exists saved captured f,
      fview vs n = Some saved /\ prospective (vcore vs) n = Some captured /\
      captured <> saved /\ fibers Σ after n = Some f /\ view_of Σ (life Σ f) = captured.
  Proof.
    intros Clear Begin.
    destruct (clear_failure_uses_optional_reset _ _ _ Clear) as (Reset & _ & saved & Saved & Obsolete).
    cbn [Optional.xstep Optional.xlab Calculus.step] in Reset.
    destruct (fibers Σ (vcore vs) n) as [f|] eqn:Actor; [|discriminate].
    destruct (life Σ f) as [[error|]| | |] eqn:Failed; try discriminate.
    injection Reset as Reset.
    destruct (optional_begin_commits_prospective_view _ _ _ Begin) as (captured & actor & Target & At & ActualView).
    rewrite <- Reset, (inactive_reset_keeps_prospective_view _ _ _ _ Actor Failed) in Target.
    exists saved, captured, actor. repeat split; try assumption.
    intro Same. apply Obsolete. now rewrite <- Same.
  Qed.

  Corollary clearing_preserves_optional_wellformedness vs n reset :
    Preservation.WF K_eq_dec Σ program (vcore vs) ->
    clear_failure vs n = Some reset ->
    Preservation.WF K_eq_dec Σ program (vcore reset).
  Proof.
    intros Well Clear.
    apply clear_failure_uses_optional_reset in Clear as [Transition _].
    eapply Optional.xpreservation; eassumption.
  Qed.
End OptionalViewFail.

Print Assumptions current_capture_checks_presence_and_pids.
Print Assumptions program_failure_marks_only_the_current_capture.
Print Assumptions program_failure_preserves_optional_wellformedness.
Print Assumptions program_failure_agrees_with_superseded_at_fixed_presence.
Print Assumptions clear_eligibility_matches_recompiled_viewfail.
Print Assumptions optional_begin_commits_prospective_view.
Print Assumptions clear_then_begin_changes_full_capture.
Print Assumptions clearing_preserves_optional_wellformedness.
