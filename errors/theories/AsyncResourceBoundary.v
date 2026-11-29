(** * The Core boundary of a late asynchronous acquisition

    A successful host result can be committed as a native service operation
    only while the requesting fiber is still Loading the matching program
    and its native operation binding still matches. A disposed fiber can land this
    in-flight operation, then divert and use the ordinary resource undo.
    Once diversion has happened, no native LStep can commit a result.

    The lemmas concern the native commit and undo. An extension for results
    arriving after diversion needs a separate host obligation for physical
    compensation, without fabricating an operation in the Core journal. *)

From Stdlib Require Import List PeanoNat Bool RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Recovery.
From CordisErr Require Import Async Resource.
Import ListNotations.

Section NativeBoundary.
  Context {K C : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) (prog : C -> @Component K Σ C).
  Variable IsAcq : Op Σ -> bool.

  Local Notation State := (@State K Σ C).
  Local Notation step := (step key_eq Σ prog).
  Local Notation rstep := (rstep key_eq Σ prog IsAcq).

  (** In the prepare/commit interpretation of Async, an external answer
      selects the operation that the current native program can commit. *)
  Lemma prepared_operation {E R : Type} (world : E -> option R)
      (request : E) (answer : R) (k : K) (acquire : R -> Op Σ)
      (body : Out Σ -> @EProg K Σ C E R) :
    world request = Some answer ->
    Async.unfold Σ E R world (EExt Σ E R request (fun data => EOp Σ E R k (acquire data) body)) =
    POp k (acquire answer) (fun result => Async.unfold Σ E R world (body result)).
  Proof. intro Answer. cbn [Async.unfold]. now rewrite Answer. Qed.

  Lemma refused_preparation {E R : Type} (world : E -> option R)
      (request : E) (continuation : R -> @EProg K Σ C E R) :
    world request = None ->
    Async.unfold Σ E R world (EExt Σ E R request continuation) = PFail.
  Proof. intro Answer. cbn [Async.unfold]. now rewrite Answer. Qed.

  (** Resolve the operand exactly as the core loader does, including an
      actor's own provision when the key is not a declared dependency. *)
  Lemma op_binding_inputs (γ : State) n f k w b :
    Recovery.op_binding key_eq Σ prog γ n f k w = Some b ->
    binds Σ γ k = Some b /\
    (if kmem key_eq k (deps Σ (prog (comp Σ f))) then lookup_view key_eq k w
     else match binds Σ γ k with
          | Some own => if Nat.eqb (owner Σ own) n then Some (pid Σ own) else None
          | None => None end) = Some (pid Σ b).
  Proof.
    unfold Recovery.op_binding.
    remember (if kmem key_eq k (deps Σ (prog (comp Σ f))) then lookup_view key_eq k w
      else match binds Σ γ k with
           | Some own => if Nat.eqb (owner Σ own) n then Some (pid Σ own) else None
           | None => None end) as resolved.
    destruct resolved as [provider|]; destruct (binds Σ γ k) as [bound|]; try discriminate.
    destruct (Nat.eqb (pid Σ bound) provider) eqn:Exact; [|discriminate].
    intros [= <-]. apply Nat.eqb_eq in Exact. split; [reflexivity|now rewrite Exact].
  Qed.

  Theorem disposed_acquisition_can_land_then_divert
      (γ : State) n f k a κ acc w b s' undo result :
    fibers Σ γ n = Some f ->
    disposed Σ f = true ->
    life Σ f = Loading Σ (POp k a κ) acc w ->
    Recovery.op_binding key_eq Σ prog γ n f k w = Some b ->
    run a (next Σ γ) (bst Σ b) = Some (s', undo, result) ->
    IsAcq a = true ->
    exists landed diverted f',
      step γ (LStep n) = Some landed /\
      next Σ landed = S (next Σ γ) /\
      oplog Σ landed (next Σ γ) = Some a /\
      fibers Σ landed n = Some f' /\
      life Σ f' = Loading Σ (κ result) (UOp Σ k (pid Σ b) (next Σ γ) undo :: acc) w /\
      target_is key_eq Σ prog landed n w = false /\
      step landed (LDivert n) = Some diverted /\
      popped Σ IsAcq diverted n = Some (next Σ γ).
  Proof.
    intros Fiber Disposed LoadingState Resolved Result Acquire.
    apply op_binding_inputs in Resolved as (Binding & Selected).
    cbn [Calculus.step]. rewrite Fiber, LoadingState.
    cbn [may_step load_step]; cbn zeta.
    rewrite Selected, Binding, Nat.eqb_refl, Result.
    eexists. eexists. eexists.
    split; [reflexivity|].
    split; [reflexivity|].
    split.
    { cbn [set_life set_fiber with_fibers bump log_op oplog with_binds].
      now rewrite Nat.eqb_refl. }
    rewrite fibers_set_life, Nat.eqb_refl.
    split; [reflexivity|]. split; [reflexivity|].
    match goal with
    | |- target_is _ _ _ ?landed n w = false /\ _ =>
        assert (Stale : target_is key_eq Σ prog landed n w = false)
    end.
    { unfold target_is, target. rewrite fibers_set_life, Nat.eqb_refl.
      cbn [disposed]. now rewrite Disposed. }
    split; [exact Stale|].
    cbn [Calculus.step life]. rewrite Stale.
    split; [reflexivity|].
    unfold popped. rewrite fibers_set_life, Nat.eqb_refl.
    cbn [life set_life set_fiber with_fibers bump log_op oplog with_binds].
    now rewrite Nat.eqb_refl, Acquire.
  Qed.

  Theorem diverted_fiber_cannot_commit (γ diverted : State) n :
    step γ (LDivert n) = Some diverted ->
    step diverted (LStep n) = None.
  Proof.
    cbn [Calculus.step].
    destruct (fibers Σ γ n) as [f|]; [|discriminate].
    destruct (life Σ f) as [|p acc w| |]; try discriminate.
    destruct (target_is key_eq Σ prog γ n w); [discriminate|].
    intros [= <-]. now rewrite fibers_set_life, Nat.eqb_refl.
  Qed.

  (** The same Core undo is used for either host release outcome. The
      operation token comes from the actual stack head and operation log. *)
  Theorem native_acquisition_outcomes (γ cleared : State) n t done failed :
    popped Σ IsAcq γ n = Some t ->
    step γ (LUndo n) = Some cleared ->
    rstep (mkR Σ γ done failed) (RCore (LUndo n)) =
      Some (mkR Σ cleared (t :: done) failed) /\
    rstep (mkR Σ γ done failed) (RFail n) =
      Some (mkR Σ cleared done (t :: failed)).
  Proof.
    intros Head Undo. cbn [Resource.rstep rcore released leaked].
    now rewrite Head, Undo.
  Qed.
End NativeBoundary.

Module Example.
  Definition counter : Service :=
    {| St := nat; st_eq := eq; st_eq_equiv := eq_equivalence;
       Op := unit; Out := unit;
       run := fun _ _ n => Some (S n, Nat.pred, tt) |}.

  Inductive Kind := Provider | Requester | RefusingRequester.

  Definition requests := @EExt nat counter Kind unit unit tt
    (fun answer => EOp counter unit unit 0 answer (fun _ => EDone counter unit unit)).
  Definition extended_programs (c : Kind) : @XComponent nat counter Kind unit unit :=
    match c with
    | Provider => mkX counter unit unit [] [0]
        (EProvide counter unit unit 0 0 (EDone counter unit unit)) []
    | Requester | RefusingRequester => mkX counter unit unit [0] [] requests []
    end.
  Definition example_world (c : Kind) (_ : unit) :=
    match c with RefusingRequester => None | _ => Some tt end.
  Definition programs := prog' counter unit unit extended_programs example_world.

  Definition is_acquire (_ : unit) := true.
  Definition loading : list (@RLabel Kind) :=
    map RCore [OInsert Provider; LBegin 0; LStep 0; LStep 0;
               OInsert Requester; LBegin 2].
  Definition prefix := loading ++ [RCore (ODispose 2)].
  Local Notation run :=
    (rrun_labels Nat.eq_dec counter programs is_acquire (@rinit nat counter Kind)).

  Example landing_before_diversion_can_be_released_or_logged :
    match
      run (prefix ++ [RCore (LStep 2); RCore (LDivert 2); RCore (LUndo 2);
                      RCore (LUnloaded 2)]),
      run (prefix ++ [RCore (LStep 2); RCore (LDivert 2); RFail 2;
                      RCore (LUnloaded 2)])
    with
    | Some success, Some failure =>
      released counter success = [3] /\ leaked counter success = [] /\
      released counter failure = [] /\ leaked counter failure = [3] /\
      rcore counter success = rcore counter failure /\
      option_map (bst counter) (binds counter (rcore counter failure) 0) = Some 0
    | _, _ => False
    end.
  Proof. vm_compute. repeat split. Qed.

  Example diversion_before_result_rejects_native_commit :
    run (prefix ++ [RCore (LDivert 2); RCore (LStep 2)]) = None.
  Proof. vm_compute. reflexivity. Qed.
  (** Neither the fiber, its program and capture, nor Core's next token
      identify the episode when a restart is followed by a new begin.
      A host receipt for the old request must identify its reservation. *)
  Example restart_can_repeat_the_entire_requester_fiber :
    match run loading,
      run (loading ++ [RCore (ORestart 2); RCore (LUnloaded 2); RCore (LBegin 2)])
    with
    | Some first, Some second =>
        fibers counter (rcore counter first) 2 =
          fibers counter (rcore counter second) 2 /\
        next counter (rcore counter first) = next counter (rcore counter second)
    | _, _ => False
    end.
  Proof. vm_compute. split; reflexivity. Qed.

  Example a_refused_preparation_leaves_no_acquisition_to_release :
    match run (map RCore [OInsert Provider; LBegin 0; LStep 0; LStep 0;
      OInsert RefusingRequester; LBegin 2; LStep 2; LUnloaded 2])
    with
    | Some failed =>
      oplog counter (rcore counter failed) 3 = None /\
      released counter failed = [] /\ leaked counter failed = [] /\
      option_map (life counter) (fibers counter (rcore counter failed) 2) =
        Some (Inactive counter (Some EUser))
    | None => False
    end.
  Proof. vm_compute. repeat split. Qed.

  Example each_committed_episode_records_its_own_token :
    match run (loading ++ [RCore (LStep 2); RCore (ORestart 2);
                          RCore (LUndo 2); RCore (LUnloaded 2);
                          RCore (LBegin 2); RCore (LStep 2); RCore (ODispose 2);
                          RCore (LDivert 2); RFail 2; RCore (LUnloaded 2)])
    with
    | Some final =>
        released counter final = [3] /\ leaked counter final = [4] /\
        option_map (bst counter) (binds counter (rcore counter final) 0) = Some 0
    | None => False
    end.
  Proof. vm_compute. repeat split. Qed.

  Example full_retirement_keeps_only_the_release_outcome :
    match run (prefix ++ [RCore (LStep 2); RCore (LDivert 2); RFail 2;
                          RCore (LUnloaded 2); RCore (LRemove 2);
                          RCore (ODispose 0); RCore (LLeave 0); RCore (LUndo 0);
                          RCore (LUnloaded 0); RCore (LRemove 0)]) with
    | Some drained =>
        released counter drained = [] /\ leaked counter drained = [3] /\
        fibers counter (rcore counter drained) 0 = None /\
        fibers counter (rcore counter drained) 2 = None /\
        binds counter (rcore counter drained) 0 = None
    | None => False
    end.
  Proof. vm_compute. repeat split. Qed.
End Example.

Print Assumptions prepared_operation.
Print Assumptions refused_preparation.
Print Assumptions disposed_acquisition_can_land_then_divert.
Print Assumptions diverted_fiber_cannot_commit.
Print Assumptions native_acquisition_outcomes.
Print Assumptions Example.landing_before_diversion_can_be_released_or_logged.
Print Assumptions Example.diversion_before_result_rejects_native_commit.
Print Assumptions Example.restart_can_repeat_the_entire_requester_fiber.
Print Assumptions Example.a_refused_preparation_leaves_no_acquisition_to_release.
Print Assumptions Example.each_committed_episode_records_its_own_token.
Print Assumptions Example.full_retirement_keeps_only_the_release_outcome.
