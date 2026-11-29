(** * Executable examples for the lexical rank certificate *)
From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Service Calculus Progress Services.Registry.
From CordisKeys Require Import Scoped ScopedTerm ScopedLexicalRank.
Import ListNotations.

Module LexicalExamples.
  Definition Σ : Service := Registry nat nat Nat.eq_dec.
  Definition empty_store : St Σ := fun _ => None.
  Definition put name (program : @Prog nat Σ nat) := PProvide (Σ := Σ) name empty_store program.
  Definition component deps privs body slot : @Scoped.XComponent nat Σ nat :=
    @Scoped.mkX nat Σ nat deps privs [] (fun _ => 0) body [] slot.

  Definition capture {M : Type} (state : @State (@Scoped.Key M) Σ (@Scoped.XC M nat)) fiber :=
    option_map (fun record => (is_active Σ (life Σ record), view_of Σ (life Σ record)))
      (fibers Σ state fiber).

  Definition initial {M : Type} : @State (@Scoped.Key M) Σ (@Scoped.XC M nat) :=
    @init (@Scoped.Key M) Σ (@Scoped.XC M nat).

  Local Notation name_eq := (lexical_name_eq_dec Nat.eq_dec Nat.eq_dec).

  Section DisjointBranches.
    (** The first child privately supplies name 1 and reads its ancestor's
        name 0. The second privately supplies name 0 and reads its
        ancestor's name 1. The two children cannot see each other. *)
    Definition source_table c :=
      match c with
      | 0 => component [] [0] (put 0 (PSpawn 2 PDone)) 0
      | 1 => component [] [1] (put 1 (PSpawn 3 PDone)) 1
      | 2 => component [Scoped.Local 0] [1] (put 1 PDone) 2
      | 3 => component [Scoped.Local 1] [0] (put 0 PDone) 3
      | _ => component [] [] PDone c
      end.

    Definition word {X} (first second : X) :=
      [OInsert first; LBegin 0; LStep 0; LStep 0; LStep 0;
        LBegin 2; LStep 2; LStep 2;
        OInsert second; LBegin 4; LStep 4; LStep 4; LStep 4;
        LBegin 6; LStep 6; LStep 6].

    Definition source_run :=
      @Scoped.krun nat Nat.eq_dec Σ nat source_table initial (word 0 1).

    Theorem children_capture_disjoint_ancestors :
      option_map (fun state => (capture state 2, capture state 6)) source_run =
      Some (Some (true, [(([Scoped.Rt 0], 0), 1)]), Some (true, [(([Scoped.Rt 1], 1), 5)])).
    Proof. vm_compute. reflexivity. Qed.

    Theorem unqualified_rank_is_impossible :
      ~ exists rank : nat -> nat, forall a b,
        ScopedTerm.KAbove Σ source_table a b -> rank a < rank b.
    Proof.
      intros (rank & Increasing).
      assert (Left : ScopedTerm.KAbove Σ source_table 2 3) by
        (left; exists 1; vm_compute; auto).
      assert (Right : ScopedTerm.KAbove Σ source_table 3 2) by
        (left; exists 0; vm_compute; auto).
      pose proof (Increasing _ _ Left).
      pose proof (Increasing _ _ Right). lia.
    Qed.

    Definition branch_rank c := if c <? 2 then 0 else 1.
    Definition root_component c := c <> 2 /\ c <> 3.
    Definition ancestry c := match c with 2 => [0] | 3 => [1] | _ => [] end.
    Definition same_component (c : nat) := c.
    Definition child_component (_ c : nat) := c.
    Definition renamed := rekey_table Nat.eq_dec Σ source_table
      same_component ancestry child_component same_component.

    Lemma lexical_rank_suffices a b :
      LexicalAbove Nat.eq_dec Σ source_table root_component a b -> branch_rank a < branch_rank b.
    Proof.
      intros [[Spawn|Reaction]|(name & Export & _)].
      - destruct a as [|[|[|[|a]]]]; cbn [source_table component xbody put] in Spawn;
          repeat match goal with Here : SpawnIn _ _ _ |- _ => inversion Here; subst; clear Here end;
          vm_compute; lia.
      - destruct a as [|[|[|[|a]]]]; inversion Reaction.
      - destruct a as [|[|[|[|a]]]]; inversion Export.
    Qed.

    Lemma branch_contexts c : ContextOf Σ source_table root_component c (ancestry c).
    Proof.
      destruct c as [|[|[|[|c]]]]; cbn [ancestry].
      - apply RootContext. unfold root_component. lia.
      - apply RootContext. unfold root_component. lia.
      - apply ChildContext; [apply RootContext; unfold root_component; lia|].
        left. apply spi_prov, spi_here.
      - apply ChildContext; [apply RootContext; unfold root_component; lia|].
        left. apply spi_prov, spi_here.
      - apply RootContext. unfold root_component. lia.
    Qed.

    Theorem rekeyed_branches_have_a_bounded_upstream_rank :
      (forall a b, ScopedTerm.KAbove Σ renamed a b -> branch_rank a < branch_rank b) /\
      (forall c, branch_rank c <= 1).
    Proof.
      split.
      - exact (contextual_rank_recovers_kabove Nat.eq_dec Σ source_table branch_rank root_component lexical_rank_suffices
                  same_component ancestry child_component same_component branch_contexts
                 (fun _ _ _ => eq_refl)).
      - intros c. unfold branch_rank. destruct (c <? 2); lia.
    Qed.

    Definition renamed_run :=
      @Scoped.krun (LexicalName nat nat) name_eq Σ nat renamed initial (word 0 1).

    Theorem rekeyed_children_keep_provider_scopes_and_tokens :
      option_map (fun state => (capture state 2, capture state 6)) renamed_run =
      Some (Some (true, [(([Scoped.Rt 0], PrivateName 0 0), 1)]),
            Some (true, [(([Scoped.Rt 1], PrivateName 1 1), 5)])).
    Proof. vm_compute. reflexivity. Qed.
  End DisjointBranches.

  Section Shadowing.
    (** The root provides two names. Its child shadows one of them. The
        descendant must capture the nearest provision of the first and
        the farther provision of the second. *)
    Definition put_value name value (program : @Prog nat Σ nat) :=
      PProvide (Σ := Σ) name (fun entry => if entry =? 7 then Some value else None) program.

    Definition expect_value name expected (program : @Prog nat Σ nat) :=
      POp (Σ := Σ) name (Lookup nat nat 7) (fun out =>
        match out with
        | Some value => if value =? expected then program else PFail
        | None => PFail
        end).

    Definition shadow_table c :=
      match c with
      | 0 => component [] [11; 12] (put_value 11 40 (put_value 12 50 (PSpawn 1 PDone))) 0
      | 1 => component [] [11] (put_value 11 70 (PSpawn 2 PDone)) 1
      | 2 => component [Scoped.Local 11; Scoped.Local 12] []
               (expect_value 11 70 (expect_value 12 50 PDone)) 2
      | _ => component [] [] PDone c
      end.

    Definition shadow_ancestry c := match c with 1 => [0] | 2 => [1; 0] | _ => [] end.
    Definition shadow_renamed := rekey_table Nat.eq_dec Σ shadow_table
      same_component shadow_ancestry child_component same_component.

    Definition shadow_word {X} (root : X) :=
      [OInsert root; LBegin 0; LStep 0; LStep 0; LStep 0; LStep 0;
        LBegin 3; LStep 3; LStep 3; LStep 3; LBegin 5; LStep 5; LStep 5; LStep 5].

    Theorem rekeying_preserves_near_and_far_captures :
      option_map (fun state => capture state 5)
        (@Scoped.krun nat Nat.eq_dec Σ nat shadow_table initial (shadow_word 0)) =
        Some (Some (true, [(([Scoped.Sp 0; Scoped.Rt 0], 11), 4); (([Scoped.Rt 0], 12), 2)])) /\
      option_map (fun state => capture state 5)
        (@Scoped.krun (LexicalName nat nat) name_eq Σ nat shadow_renamed initial (shadow_word 0)) =
        Some (Some (true, [(([Scoped.Sp 0; Scoped.Rt 0], PrivateName 1 11), 4);
                           (([Scoped.Rt 0], PrivateName 0 12), 2)])).
    Proof. vm_compute. split; reflexivity. Qed.
  End Shadowing.

  Section PrivateAndExported.
    Definition exported deps privs names priority body slot : @Scoped.XComponent nat Σ nat :=
      @Scoped.mkX nat Σ nat deps privs names (fun _ => priority) body [] slot.

    Definition overlap_table c :=
      match c with
      | 0 => exported [] [11; 12] [11] 5
               (put_value 11 101 (put_value 12 301 (PSpawn 2 PDone))) 0
      | 1 => exported [] [] [11] 9 (put_value 11 202 PDone) 1
      | 2 => component [Scoped.Local 11] [] (expect_value 11 101 PDone) 2
      | 3 => component [Scoped.Global 11] [] (expect_value 11 202 PDone) 3
      | _ => component [] [] PDone c
      end.

    Definition overlap_roots c := c <> 2.
    Definition overlap_ancestry c := match c with 2 => [0] | _ => [] end.
    Definition overlap_rekeyed := rekey_table Nat.eq_dec Σ overlap_table
      same_component overlap_ancestry child_component same_component.

    Definition original_provider_word : list (@Calculus.Label nat) :=
      [OInsert 0; LBegin 0; LStep 0; LStep 0; LStep 0; LStep 0].

    Definition overlap_word : list (@Calculus.Label nat) :=
      original_provider_word ++
      [OInsert 1; LBegin 4; LStep 4; LStep 4;
       LBegin 3; LStep 3; LStep 3;
       OInsert 3; LBegin 7; LStep 7; LStep 7].

    Definition overlap_source_run :=
      @Scoped.krun nat Nat.eq_dec Σ nat overlap_table initial overlap_word.
    Definition overlap_rekeyed_run :=
      @Scoped.krun (LexicalName nat nat) name_eq Σ nat overlap_rekeyed initial overlap_word.
    Definition original_provider_run :=
      @Scoped.krun (LexicalName nat nat) name_eq Σ nat overlap_rekeyed initial original_provider_word.

    Definition binding_id {M : Type} (state : @State (@Scoped.Key M) Σ (@Scoped.XC M nat))
        (s : Scoped.Scope) (name : M) :=
      option_map (fun b => (owner Σ b, pid Σ b)) (binds Σ state (s, name)).

    Definition provided_ids {M : Type} (state : @State (@Scoped.Key M) Σ (@Scoped.XC M nat)) id :=
      option_map (fun f => Scoped.omap (fun u =>
        match u with UProv _ _ p => Some p | _ => None end) (acc_of Σ (life Σ f)))
        (fibers Σ state id).

    Theorem overlapping_export_is_one_physical_provision :
      option_map (fun s =>
        (binding_id s [Scoped.Rt 0] (PublicName 11),
         binding_id s [Scoped.Rt 0] (PrivateName 0 11),
         binding_id s [Scoped.Rt 0] (PrivateName 0 12),
         provided_ids s 0)) original_provider_run =
      Some (Some (0, 1), None, Some (0, 2), Some [2; 1]).
    Proof. vm_compute. reflexivity. Qed.

    Theorem local_uses_ancestor_and_global_uses_higher_exporter :
      option_map (fun s => (capture s 3, capture s 7,
        Scoped.candidate Nat.eq_dec Σ overlap_table s 11 0,
        Scoped.select Nat.eq_dec Σ overlap_table s 11)) overlap_source_run =
      Some (Some (true, [(([Scoped.Rt 0], 11), 1)]),
            Some (true, [(([Scoped.Rt 1], 11), 5)]), Some ([Scoped.Rt 0], 5), Some [Scoped.Rt 1]) /\
      option_map (fun s => (capture s 3, capture s 7,
        Scoped.candidate name_eq Σ overlap_rekeyed s (PublicName 11) 0,
        Scoped.select name_eq Σ overlap_rekeyed s (PublicName 11))) overlap_rekeyed_run =
      Some (Some (true, [(([Scoped.Rt 0], PublicName 11), 1)]),
            Some (true, [(([Scoped.Rt 1], PublicName 11), 5)]), Some ([Scoped.Rt 0], 5), Some [Scoped.Rt 1]).
    Proof. split; vm_compute; reflexivity. Qed.

    Theorem private_only_provider_does_not_create_public_candidate :
      xexports Σ (overlap_rekeyed 0) = [PublicName 11] /\
      option_map (fun s => (binding_id s [Scoped.Rt 0] (PrivateName 0 12),
        binding_id s [Scoped.Rt 0] (PublicName 12),
        Scoped.candidate name_eq Σ overlap_rekeyed s (PublicName 12) 0,
        Scoped.select name_eq Σ overlap_rekeyed s (PublicName 12))) original_provider_run =
      Some (Some (0, 2), None, None, None).
    Proof. split; vm_compute; reflexivity. Qed.

    Lemma overlap_contexts c : ContextOf Σ overlap_table overlap_roots c (overlap_ancestry c).
    Proof.
      destruct c as [|[|[|c]]]; cbn [overlap_ancestry].
      - apply RootContext. unfold overlap_roots. lia.
      - apply RootContext. unfold overlap_roots. lia.
      - apply ChildContext.
        + apply RootContext. unfold overlap_roots. lia.
        + left. apply spi_prov, spi_prov, spi_here.
      - apply RootContext. unfold overlap_roots. lia.
    Qed.

    Theorem higher_exporter_constrains_an_exported_local_use :
      LexicalAbove Nat.eq_dec Σ overlap_table overlap_roots 1 2.
    Proof.
      right. exists 11. split; [now left|]. right. split; [now left|].
      exists [0], 0. split; [exact (overlap_contexts 2)|].
      split; [reflexivity|now left].
    Qed.

    Lemma value_check_does_not_spawn name expected chosen :
      ~ SpawnIn Σ chosen (expect_value name expected PDone).
    Proof.
      intro Spawn. unfold expect_value in Spawn. inversion Spawn; subst.
      match goal with
      | Here : SpawnIn _ _ (match ?out with _ => _ end) |- _ =>
          destruct out as [value|]; [destruct (value =? expected)|]; inversion Here
      end.
    Qed.

    Lemma overlap_spawn_is_the_lexical_child a b :
      SpawnIn Σ b (xbody Σ (overlap_table a)) -> a = 0 /\ b = 2.
    Proof.
      intro Spawn.
      destruct a as [|[|[|[|a]]]]; cbn [overlap_table exported component xbody put_value] in Spawn.
      - unfold put_value in Spawn.
        repeat match goal with
        | Here : SpawnIn _ _ (PProvide _ _ _) |- _ => inversion Here; subst; clear Here
        | Here : SpawnIn _ _ (PSpawn _ _) |- _ => inversion Here; subst; clear Here
        | Here : SpawnIn _ _ PDone |- _ => inversion Here
        end.
        now split.
      - unfold put_value in Spawn. inversion Spawn; subst.
        match goal with Here : SpawnIn _ _ PDone |- _ => inversion Here end.
      - exfalso. exact (value_check_does_not_spawn _ _ _ Spawn).
      - exfalso. exact (value_check_does_not_spawn _ _ _ Spawn).
      - inversion Spawn.
    Qed.

    Lemma overlap_rank_is_strict a b :
      LexicalAbove Nat.eq_dec Σ overlap_table overlap_roots a b -> branch_rank a < branch_rank b.
    Proof.
      intros [[Spawn|Reaction]|(name & Export & Use)].
      - destruct (overlap_spawn_is_the_lexical_child _ _ Spawn) as [-> ->]. vm_compute. lia.
      - destruct a as [|[|[|[|a]]]]; inversion Reaction.
      - assert (Provider : a < 2).
        { destruct a as [|[|[|[|a]]]]; try lia; inversion Export. }
        assert (Consumer : 2 <= b).
        { destruct b as [|[|b]]; try lia; destruct Use as [Global|[Local _]]; inversion Global || inversion Local. }
        unfold branch_rank.
        assert (First : (a <? 2) = true) by now apply Nat.ltb_lt.
        assert (Second : (b <? 2) = false) by now apply Nat.ltb_ge.
        rewrite First, Second. lia.
    Qed.

    Theorem overlapping_table_has_a_bounded_upstream_rank :
      (forall a b, ScopedTerm.KAbove Σ overlap_rekeyed a b -> branch_rank a < branch_rank b) /\
      (forall c, branch_rank c <= 1).
    Proof.
      split.
      - exact (contextual_rank_recovers_kabove Nat.eq_dec Σ overlap_table branch_rank
          overlap_roots overlap_rank_is_strict same_component overlap_ancestry child_component
          same_component overlap_contexts (fun _ _ _ => eq_refl)).
      - intro c. unfold branch_rank. destruct (c <? 2); lia.
    Qed.
  End PrivateAndExported.
End LexicalExamples.

Print Assumptions LexicalExamples.children_capture_disjoint_ancestors.
Print Assumptions LexicalExamples.unqualified_rank_is_impossible.
Print Assumptions LexicalExamples.rekeyed_branches_have_a_bounded_upstream_rank.
Print Assumptions LexicalExamples.rekeyed_children_keep_provider_scopes_and_tokens.
Print Assumptions LexicalExamples.rekeying_preserves_near_and_far_captures.

Print Assumptions LexicalExamples.overlapping_export_is_one_physical_provision.
Print Assumptions LexicalExamples.local_uses_ancestor_and_global_uses_higher_exporter.
Print Assumptions LexicalExamples.private_only_provider_does_not_create_public_candidate.
Print Assumptions LexicalExamples.higher_exporter_constrains_an_exported_local_use.
Print Assumptions LexicalExamples.overlapping_table_has_a_bounded_upstream_rank.
