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
      LexicalAbove Σ source_table a b -> branch_rank a < branch_rank b.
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
      - exact (contextual_rank_recovers_kabove Nat.eq_dec Σ source_table branch_rank lexical_rank_suffices
                 root_component same_component ancestry child_component same_component branch_contexts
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
End LexicalExamples.

Print Assumptions LexicalExamples.children_capture_disjoint_ancestors.
Print Assumptions LexicalExamples.unqualified_rank_is_impossible.
Print Assumptions LexicalExamples.rekeyed_branches_have_a_bounded_upstream_rank.
Print Assumptions LexicalExamples.rekeyed_children_keep_provider_scopes_and_tokens.
Print Assumptions LexicalExamples.rekeying_preserves_near_and_far_captures.
