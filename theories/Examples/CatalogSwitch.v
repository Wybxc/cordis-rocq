(** * A catalog switch with both ways of creating child fibers

    The old root reads its own binding. The successful response spawns
    one child, and a later external reaction spawns a different child.
    The catalog switch happens after the read chooses the continuation
    and before the continuation spawns. The added provider declaration
    causes a conflict if an orchestration input actually inserts it. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Service Calculus Progress CatalogExtension Services.Contrib.
Import ListNotations.

Local Definition Sigma : Service := Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => true) (fun v => v).
Local Definition initial : @State nat Sigma nat := @init nat Sigma nat.
Local Definition idle : @Component nat Sigma nat := mkComponent [] [] PDone [].

Local Definition read_spawn (answer : Out Sigma) : @Prog nat Sigma nat :=
  match answer with
  | Some (ROne _ _) => PSpawn 1 PDone
  | _ => PDone
  end.

Local Definition catalog (extension : bool) (c : nat) : @Component nat Sigma nat :=
  match c with
  | 0 => mkComponent [] [0]
      (PProvide (Σ := Sigma) 0 [(1, 0, 7)] (POp (Σ := Sigma) 0 (Read 0 0) read_spawn)) [2]
  | 3 => if extension then mkComponent [] [0] (PProvide (Σ := Sigma) 0 [] PDone) [] else idle
  | _ => idle
  end.

Local Definition old (c : nat) : Prop := c < 3.

Local Lemma agrees c : old c -> catalog false c = catalog true c.
Proof. unfold old. destruct c as [|[|[|c]]]; [reflexivity..|lia]. Qed.

Local Lemma closed c d : old c -> Spawns Sigma (catalog false) c d -> old d.
Proof.
  unfold old, Spawns. intros Old [Spawn | Handler].
  - destruct c as [|[|[|c]]]; [|inversion Spawn|inversion Spawn|lia].
    change (SpawnIn Sigma d (PProvide (Σ := Sigma) 0 [(1, 0, 7)] (POp (Σ := Sigma) 0 (Read 0 0) read_spawn))) in Spawn.
    inversion Spawn as [| |? ? ? ViaRead |]; subst.
    inversion ViaRead as [|? ? ? answer ViaAnswer | |]; subst.
    destruct answer as [[|t v|]|]; cbn [read_spawn] in ViaAnswer; try solve [inversion ViaAnswer].
    inversion ViaAnswer; subst; [lia | match goal with H : SpawnIn _ _ PDone |- _ => inversion H end].
  - destruct c as [|[|[|c]]]; cbn in Handler; try contradiction; [|lia].
    destruct Handler as [<-|[]]. lia.
Qed.

Local Definition prefix : list (@Label nat) :=
  [OInsert 0; LBegin 0; LStep 0; LStep 0].
Local Definition suffix : list (@Label nat) :=
  [LStep 0; LStep 0; OReact 0 0; LBegin 3; LStep 3; LBegin 4; LStep 4].
Local Definition example_run extension word := run_labels Nat.eq_dec Sigma (catalog extension) initial word.

Example switch_with_live_continuation_is_exact :
  (match example_run false prefix with
   | Some middle => run_labels Nat.eq_dec Sigma (catalog true) middle suffix
   | None => None
   end) = example_run true (prefix ++ suffix).
Proof.
  eapply (catalog_switch Nat.eq_dec Sigma (catalog false) (catalog true) old agrees closed).
  - apply catalog_state_init.
  - constructor; [change (0 < 3); lia | repeat constructor].
Qed.

Local Definition child (s : @State nat Sigma nat) n :=
  option_map (fun f => (comp Sigma f, parent Sigma f, is_active Sigma (life Sigma f))) (fibers Sigma s n).

Example both_children_reach_active :
  option_map (fun s => (child s 3, child s 4)) (example_run true (prefix ++ suffix)) =
    Some (Some (1, Some 0, true), Some (2, Some 0, true)).
Proof. vm_compute. reflexivity. Qed.

Example inserting_new_provider_can_change_the_result :
  (exists s, example_run false [OInsert 0; OInsert 3] = Some s) /\
  example_run true [OInsert 0; OInsert 3] = None.
Proof. split; [eexists|]; vm_compute; reflexivity. Qed.

Print Assumptions Cordis.Examples.CatalogSwitch.switch_with_live_continuation_is_exact.
Print Assumptions Cordis.Examples.CatalogSwitch.both_children_reach_active.
Print Assumptions Cordis.Examples.CatalogSwitch.inserting_new_provider_can_change_the_result.
