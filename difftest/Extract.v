(** * The calculus as an executable reference for differential testing

    The step function of [Calculus.v] instantiated with natural-number keys,
    the name-keyed registry of [Services/Registry.v] (names and values are
    natural numbers) as the one service, and components named by natural
    numbers. The component table [prog] stays a parameter: the replay driver
    builds it from the test case.

    Nothing here is proved; the definitions only fix the instance and
    collect what the driver needs. The extracted code is the calculus's own
    [step]; the driver (calc/replay.ml) only chooses labels and compares
    states. *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Services.Registry Services.Listeners.
From CordisErr Require Import ViewFail.
Import ListNotations.

Definition ΣR : Service := Registry nat nat Nat.eq_dec.

Definition DComp := @Component nat ΣR nat.
Definition DProg := @Prog nat ΣR nat.
Definition DState := @State nat ΣR nat.
Definition DLabel := @Label nat.

Definition dinit : DState := @init nat ΣR nat.

Definition dstep (prog : nat -> DComp) (γ : DState) (ℓ : DLabel) : option DState :=
  step Nat.eq_dec ΣR prog γ ℓ.

(** The lifecycle labels enabled at [γ]: empty exactly when [γ] is quiet. *)
Definition denabled (prog : nat -> DComp) (γ : DState) : list DLabel :=
  filter (fun ℓ => match dstep prog γ ℓ with Some _ => true | None => false end)
         (flat_map (@lifecycle_labels nat) (names ΣR γ)).

(** Program constructors at this instance, so the driver needs no casts. *)
Definition dop (k : nat) (x v : nat) (P : DProg) : DProg :=
  POp (Σ := ΣR) k (Register nat nat x v) (fun _ => P).
Definition dprovide (k : nat) (entries : list (nat * nat)) (P : DProg) : DProg :=
  PProvide (Σ := ΣR) k (fold_right (A := St ΣR) (fun '(x, v) s => upd nat nat Nat.eq_dec s x (Some v))
                         (fun _ => None) entries) P.
Definition dspawn (c : nat) (P : DProg) : DProg := PSpawn (Σ := ΣR) c P.
Definition ddone : DProg := PDone (Σ := ΣR).
Definition dfail : DProg := PFail (Σ := ΣR).
Definition dcomp (deps provs : list nat) (body : DProg) : DComp :=
  mkComponent deps provs body [].

(** The name an [UOp] item registered, read from the ghost operation log. *)
Definition dop_name (γ : DState) (tok : nat) : option nat :=
  match oplog ΣR γ tok with
  | Some a => match (a : ROp nat nat) with Register _ _ x _ => Some x | Lookup _ _ _ => None end
  | None => None
  end.

(** Readers, so the driver never looks inside the service's types. *)

(** The binding of [k]: its owner, and the value registered under each of [xs]. *)
Definition dbinding (γ : DState) (k : nat) (xs : list nat) : option (nat * list (option nat)) :=
  match binds ΣR γ k with
  | Some b => Some (owner ΣR b, map (fun x => (bst ΣR b : St ΣR) x) xs)
  | None => None
  end.

(** The next instruction of a program: 0 done, 1 fail, 2 op [k; x; v] (or
    [k] for a lookup), 3 provide [k], 4 spawn [c]. *)
Definition dinstr (P : DProg) : nat * list nat :=
  match P with
  | PDone => (0, [])
  | PFail => (1, [])
  | POp k a _ =>
      match (a : ROp nat nat) with
      | Register _ _ x v => (2, [k; x; v])
      | Lookup _ _ _ => (2, [k])
      end
  | PProvide k _ _ => (3, [k])
  | PSpawn c _ => (4, [c])
  end.

(** ** A second instance: contributions

    For plugins written in the EDSL and run on Cordis through
    edsl/runtime/cordis.js. Their service is a multiset of contributions
    ([Services/Listeners.v], natural-number contributions): a put appends,
    its inverse takes the item out again. Same core [step], so the state
    types are the ones above. *)

Definition ΣL : Service := Listeners nat Nat.eq_dec.

Definition LComp := @Component nat ΣL nat.
Definition LProg := @Prog nat ΣL nat.
Definition LState := @State nat ΣL nat.

Definition linit : LState := @init nat ΣL nat.

Definition lstep (prog : nat -> LComp) (γ : LState) (ℓ : DLabel) : option LState :=
  step Nat.eq_dec ΣL prog γ ℓ.

Definition lenabled (prog : nat -> LComp) (γ : LState) : list DLabel :=
  filter (fun ℓ => match lstep prog γ ℓ with Some _ => true | None => false end)
         (flat_map (@lifecycle_labels nat) (names ΣL γ)).

Definition lput (k v : nat) (P : LProg) : LProg :=
  POp (Σ := ΣL) k (@LOn nat v) (fun _ => P).
Definition lprovide (k : nat) (P : LProg) : LProg := PProvide (Σ := ΣL) k (@nil nat) P.
Definition lspawn (c : nat) (P : LProg) : LProg := PSpawn (Σ := ΣL) c P.
Definition ldone : LProg := PDone (Σ := ΣL).
Definition lfail : LProg := PFail (Σ := ΣL).
Definition lcomp (deps provs : list nat) (body : LProg) : LComp :=
  mkComponent deps provs body [].

(** The contribution an [UOp] item put. *)
Definition lop_val (γ : LState) (tok : nat) : option nat :=
  match oplog ΣL γ tok with
  | Some a => match (a : LOp nat) with LOn _ v | LPrepend _ v => Some v end
  | None => None
  end.

Definition lbinding (γ : LState) (k : nat) : option (nat * list nat) :=
  match binds ΣL γ k with
  | Some b => Some (owner ΣL b, (bst ΣL b : St ΣL))
  | None => None
  end.

(** Next instruction, as [dinstr]: a put is reported as [(2, [k; v; v])]. *)
Definition linstr (P : LProg) : nat * list nat :=
  match P with
  | PDone => (0, [])
  | PFail => (1, [])
  | POp k a _ =>
      match (a : LOp nat) with LOn _ v | LPrepend _ v => (2, [k; v; v]) end
  | PProvide k _ _ => (3, [k])
  | PSpawn c _ => (4, [c])
  end.

(** ** Failures by view, for the EDSL instance

    edsl/runtime/cordis.js follows [errors/theories/ViewFail.v]: a failure
    counts for the view it happened under, and is cleared ([VClear]) once
    the fiber's target has moved on. The replay keeps the [fview] map beside
    the core state for cases written in the EDSL. *)

Definition LVState := @VState nat ΣL nat.

Definition lvinit : LVState := @vinit nat ΣL nat.

Definition lvstep (prog : nat -> LComp) (vs : LVState) (ℓ : @VLabel nat) : option LVState :=
  vstep Nat.eq_dec ΣL prog vs ℓ.

(** The labels enabled at [vs], [VClear] included. *)
Definition lvenabled (prog : nat -> LComp) (vs : LVState) : list (@VLabel nat) :=
  filter (fun ℓ => match lvstep prog vs ℓ with Some _ => true | None => false end)
         (flat_map (fun n => VClear n :: map (@VCore nat) (lifecycle_labels n)) (names ΣL (vcore ΣL vs))).

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/calc".
Extraction "calculus.ml"
  dinit dstep denabled dop dprovide dspawn ddone dfail dcomp dop_name dbinding dinstr
  linit lstep lenabled lput lprovide lspawn ldone lfail lcomp lop_val lbinding linstr
  lvinit lvstep lvenabled vcore fview
  fibers binds next life comp parent disposed pid owner bst.
