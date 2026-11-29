(** * Reachable failure examples with a newly visible optional provider *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus Services.Registry Ext.Optional Ext.OptTermination.
From CordisErr Require Import ViewFail Superseded OptionalViewFail.
Import ListNotations.

Module OptionalFailureExamples.
  Definition Σ : Service := Registry nat nat Nat.eq_dec.
  Definition empty_store : St Σ := fun _ => None.
  Definition index_store : St Σ := fun key => if key =? 7 then Some 9 else None.
  Definition Xc := @Optional.C' nat nat.
  Definition OptionalState := @State nat Σ Xc.
  Definition OptionalVState := @ViewFail.VState nat Σ Xc.

  Definition provider name store : @Optional.XComponent nat Σ nat :=
    @Optional.mkX nat Σ nat [] [] [name]
      (fun _ => PProvide (Σ := Σ) name store PDone) [].

  Definition client (present : nat -> bool) : @Prog nat Σ nat :=
    PProvide (Σ := Σ) 2 empty_store
      (if present 1 then
         POp (Σ := Σ) 1 (Lookup nat nat 7) (fun value =>
           match value with Some 9 => PDone | _ => PFail end)
       else PFail).

  Definition table c : @Optional.XComponent nat Σ nat :=
    match c with
    | 0 => provider 0 empty_store
    | 1 => @Optional.mkX nat Σ nat [0] [1] [2] client []
    | _ => provider 1 index_store
    end.

  Local Notation run := (Optional.xrun Nat.eq_dec Σ table).
  Local Notation step := (Optional.xstep Nat.eq_dec Σ table).
  Local Notation program := (Optional.prog' Nat.eq_dec Σ table).
  Local Notation next_view := (OptTermination.bt Nat.eq_dec Σ table).
  Local Notation clear := (OptionalViewFail.clear_failure Nat.eq_dec Σ table).
  Local Notation settle := (OptionalViewFail.settle_program_failure Nat.eq_dec Σ table).

  Definition pending := run (@init nat Σ Xc)
    [OInsert 0; LBegin 0; LStep 0; LStep 0; OInsert 1; LBegin 2; LStep 2].

  Definition add_index (state : OptionalState) :=
    run state [OInsert 2; LBegin 4; LStep 4; LStep 4].

  Definition initially_failed : option OptionalVState :=
    match pending with
    | Some state =>
        match run state [LStep 2; LUndo 2] with
        | Some failed => ViewFail.vstep Nat.eq_dec Σ program
            (ViewFail.mkV Σ failed (fun _ => None)) (ViewFail.VCore (LUnloaded 2))
        | None => None
        end
    | None => None
    end.

  Definition after_index : option OptionalVState :=
    match initially_failed with
    | Some vs => option_map (fun γ => ViewFail.mkV Σ γ (ViewFail.fview Σ vs))
                             (add_index (ViewFail.vcore Σ vs))
    | None => None
    end.

  Definition accepted {T} (result : option T) : bool :=
    match result with Some _ => true | None => false end.

  Definition readiness (state : OptionalState) :=
    option_map (fun actor => (is_active Σ (life Σ actor), view_of Σ (life Σ actor)))
      (fibers Σ state 2).

  Example same_view_remains_failed_before_optional_provider_appears :
    option_map (fun vs => (ViewFail.fview Σ vs 2, accepted (clear vs 2))) initially_failed =
    Some (Some [(0, 1)], false).
  Proof. vm_compute. reflexivity. Qed.

  (** Unrefreshed [ViewFail] sees the same required-only view and refuses
      the clear. The Optional prospective view includes the new binding. *)
  Example present_optional_binding_requires_prospective_clear :
    option_map (fun vs =>
      (ViewFail.fview Σ vs 2, target Σ program (ViewFail.vcore Σ vs) 2,
       next_view (ViewFail.vcore Σ vs) 2,
       accepted (ViewFail.vstep Nat.eq_dec Σ program vs (ViewFail.VClear 2)),
       accepted (clear vs 2))) after_index =
    Some (Some [(0, 1)], Some [(0, 1)], Some [(0, 1); (1, 5)], false, true).
  Proof. vm_compute. reflexivity. Qed.

  Definition recovered :=
    match after_index with
    | Some vs =>
        match clear vs 2 with
        | Some reset => run (ViewFail.vcore Σ reset) [LBegin 2; LStep 2; LStep 2; LStep 2]
        | None => None
        end
    | None => None
    end.

  Example clearing_then_begin_reads_the_new_index :
    option_map readiness recovered = Some (Some (true, [(0, 1); (1, 5)])).
  Proof. vm_compute. reflexivity. Qed.

  Definition during_loading :=
    match pending with Some state => add_index state | None => None end.

  Definition outcome (state : OptionalState) :=
    match fibers Σ state 2 with
    | Some actor =>
        match life Σ actor with
        | Unloading _ acc captured error => Some (length acc, captured, error)
        | _ => None
        end
    | None => None
    end.

  (** Superseded by itself tests the old core target. Optional alone
      refuses the late LStep. The composed classification uses Optional's
      error-free LDivert and keeps the historical view. *)
  Example obsolete_explicit_failure_diverts_when_optional_presence_changes :
    option_map (fun state =>
      (accepted (step state (LStep 2)),
       option_map outcome (Superseded.sstep Nat.eq_dec Σ program state (LStep 2)),
       option_map outcome (settle state 2),
       option_map outcome (step state (LDivert 2)))) during_loading =
    Some (false, Some (Some (1, [(0, 1)], Some EUser)),
                 Some (Some (1, [(0, 1)], None)),
                 Some (Some (1, [(0, 1)], None))).
  Proof. vm_compute. reflexivity. Qed.
End OptionalFailureExamples.

Print Assumptions OptionalFailureExamples.same_view_remains_failed_before_optional_provider_appears.
Print Assumptions OptionalFailureExamples.present_optional_binding_requires_prospective_clear.
Print Assumptions OptionalFailureExamples.clearing_then_begin_reads_the_new_index.
Print Assumptions OptionalFailureExamples.obsolete_explicit_failure_diverts_when_optional_presence_changes.
