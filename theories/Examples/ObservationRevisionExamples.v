(** * A live observation can change twice within one provider generation

    These examples run the core calculus. They distinguish the observation
    history from both the provider identity and the global token counter. *)

From Stdlib Require Import List PeanoNat Permutation.
From Cordis Require Import Service Calculus Progress Services.Contrib Ext.ObservationRevision.
Import ListNotations.

Module ObservationExamples.
  Definition public_name (_ : nat) := true.
  Definition sigma := Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec public_name id.
  Local Notation world := (@State nat sigma nat).
  Local Notation component := (@Component nat sigma nat).
  Local Notation run_with := (run_labels Nat.eq_dec sigma).

  Definition low : Entry nat nat nat := (8, 0, 3).
  Definition high : Entry nat nat nat := (4, 0, 7).

  Definition provider : component := mkComponent [] [0] (PProvide (Σ:=sigma) 0 [] PDone) [].
  Definition writer (entry : Entry nat nat nat) : component :=
    mkComponent [0] [] (POp (Σ:=sigma) 0 (Contribute entry) (fun _ => PDone)) [].
  Definition watcher : component := mkComponent [0] [] PDone [].
  Definition aba_table n := match n with 0 => provider | 1 => writer high | _ => watcher end.
  Definition order_table n := match n with 0 => provider | 1 => writer low | _ => writer high end.

  Definition opening : list (@Label nat) :=
    [OInsert 0; LBegin 0; LStep 0; LStep 0; OInsert 1; OInsert 2; LBegin 2; LBegin 3].
  Definition initial := @init nat sigma nat.
  Definition observe (s : world) : option (Res nat nat) :=
    option_map (fun b => resolve nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec public_name id (bst sigma b) 0 0)
      (binds sigma s 0).

  Definition result_eq_dec (x y : Res nat nat) : {x = y} + {x <> y}.
  Proof. decide equality; apply Nat.eq_dec. Defined.
  Definition observation_eq_dec (x y : option (Res nat nat)) : {x = y} + {x <> y}.
  Proof. decide equality; apply result_eq_dec. Defined.

  Definition tracked table prefix suffix :=
    match run_with table initial prefix with
    | Some s => run_with_revision Nat.eq_dec sigma table observe observation_eq_dec s 0 suffix
    | None => None
    end.

  Definition aba_snapshot (result : option (world * nat)) :=
    option_map (fun '(s, stamp) =>
      (option_map (pid sigma) (binds sigma s 0),
       option_map (fun f => view_of sigma (life sigma f)) (fibers sigma s 3),
       next sigma s, observe s, stamp)) result.

  Definition watcher_ready := opening ++ [LStep 3].
  Definition write_step : list (@Label nat) := [LStep 2; LStep 2].
  Definition withdraw_step : list (@Label nat) := [ORestart 2; LUndo 2; LUnloaded 2].

  Theorem fixed_provider_and_global_counter_do_not_record_aba :
    aba_snapshot (tracked aba_table watcher_ready []) =
      Some (Some 1, Some [(0, 1)], 4, Some RAbsent, 0) /\
    aba_snapshot (tracked aba_table watcher_ready write_step) =
      Some (Some 1, Some [(0, 1)], 5, Some (ROne 4 7), 1) /\
    aba_snapshot (tracked aba_table watcher_ready (write_step ++ withdraw_step)) =
      Some (Some 1, Some [(0, 1)], 5, Some RAbsent, 2).
  Proof. repeat split; vm_compute; reflexivity. Qed.

  Definition other_write : list (@Label nat) := [LStep 3; LStep 3].
  Definition order_snapshot (result : option (world * nat)) :=
    option_map (fun '(s, stamp) =>
      (option_map (bst sigma) (binds sigma s 0), observe s, stamp)) result.

  Theorem equal_ending_bags_have_different_observation_histories :
    order_snapshot (tracked order_table opening (write_step ++ other_write)) =
      Some (Some [high; low], Some (ROne 4 7), 2) /\
    order_snapshot (tracked order_table opening (other_write ++ write_step)) =
      Some (Some [low; high], Some (ROne 4 7), 1) /\
    Permutation [high; low] [low; high].
  Proof. repeat split; try apply perm_swap; vm_compute; reflexivity. Qed.
End ObservationExamples.

Print Assumptions ObservationExamples.fixed_provider_and_global_counter_do_not_record_aba.
Print Assumptions ObservationExamples.equal_ending_bags_have_different_observation_histories.
