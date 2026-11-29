(** * The calculus as a reference for edsl/runtime/rt.js

    The same step function as [Extract.v], at the instance whose service has
    the shape rt.js implements: a binding holds a multiset of contributions,
    a put appends one, and its inverse takes it out again. That is
    [Services/Listeners.v] with natural-number contributions; its states are
    lists up to [Permutation], so the driver compares them as sorted lists.

    rt.js keeps a frozen part F beside the multiset and lets programs read
    it. Reads leave the state alone and push nothing onto the accumulator,
    while every [POp] pushes an undo item, so the test programs do not read.

    The rules are those of [errors/theories/ViewFail.v]: a failure counts
    for the view it happened under, and the runtime clears it ([VClear])
    once the fiber's target has moved on. Every [VClear] is a core
    [O-Reset], so runs without failures are core runs.

    Nothing here is proved; see [Extract.v]. Compile from the repository
    root with [-Q theories Cordis -Q errors/theories CordisErr]. *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Services.Listeners.
From CordisErr Require Import ViewFail.
Import ListNotations.

Definition ΣL : Service := Listeners nat Nat.eq_dec.

Definition LComp := @Component nat ΣL nat.
Definition LProg := @Prog nat ΣL nat.
Definition LCore := @State nat ΣL nat.
Definition LState := @VState nat ΣL nat.
Definition LLabel := @VLabel nat.

Definition linit : LState := @vinit nat ΣL nat.

Definition lstep (prog : nat -> LComp) (vs : LState) (ℓ : LLabel) : option LState :=
  vstep Nat.eq_dec ΣL prog vs ℓ.

(** The lifecycle labels enabled at [vs], [VClear] included: empty exactly when [vs] is [vquiet]. *)
Definition lenabled (prog : nat -> LComp) (vs : LState) : list LLabel :=
  filter (fun ℓ => match lstep prog vs ℓ with Some _ => true | None => false end)
         (flat_map (fun n => VClear n :: map (@VCore nat) (lifecycle_labels n)) (names ΣL (vcore ΣL vs))).

Definition lput (k v : nat) (P : LProg) : LProg :=
  POp (Σ := ΣL) k (@LOn nat v) (fun _ => P).
Definition lprovide (k : nat) (P : LProg) : LProg := PProvide (Σ := ΣL) k (@nil nat) P.
Definition lspawn (c : nat) (P : LProg) : LProg := PSpawn (Σ := ΣL) c P.
Definition ldone : LProg := PDone (Σ := ΣL).
Definition lfail : LProg := PFail (Σ := ΣL).
Definition lcomp (deps provs : list nat) (body : LProg) : LComp :=
  mkComponent deps provs body [].

(** The binding of [k]: its owner and its contributions. *)
Definition lbinding (γ : LCore) (k : nat) : option (nat * list nat) :=
  match binds ΣL γ k with
  | Some b => Some (owner ΣL b, (bst ΣL b : St ΣL))
  | None => None
  end.

(** The next instruction: 0 done, 1 fail, 2 put [k; v], 3 provide [k], 4 spawn [c]. *)
Definition linstr (P : LProg) : nat * list nat :=
  match P with
  | PDone => (0, [])
  | PFail => (1, [])
  | POp k a _ =>
      match (a : LOp nat) with
      | LOn _ v => (2, [k; v])
      | LPrepend _ v => (2, [k; v])
      end
  | PProvide k _ _ => (3, [k])
  | PSpawn c _ => (4, [c])
  end.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/rt".
Extraction "calculus.ml"
  linit lstep lenabled lput lprovide lspawn ldone lfail lcomp lbinding linstr
  vcore fibers binds next life comp parent disposed held.
