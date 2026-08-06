Require Import FunInd.
Require Import Lia.
Require Import Coq.Arith.Compare_dec.

Section OrderDecidability.

(* The relations Le and Gt *)
Inductive Le: nat -> nat -> Prop :=
  Le_0: forall n:nat, Le 0 n
| Le_Sn: forall n m:nat, Le n m -> Le (S n) (S m).

Inductive Gt: nat -> nat -> Prop :=
  Gt_0: forall n:nat, Gt (S n) 0
| Gt_Sn: forall n m:nat, Gt n m -> Gt (S n) (S m).

(* A boolean decider, and decidability of Le/Gt *)
Fixpoint leBool (n m:nat): bool :=
match n, m with
  0, _ => true
| _, 0 => false
| S a, S b => leBool a b
end.

Functional Scheme leBool_rec := Induction for leBool Sort Set.

Lemma Le_Gt_dec: forall n m:nat, {(Le n m)}+{(Gt n m)}.
Proof.
intros n m.
functional induction (leBool n m).
left; constructor.
right; constructor.
elim IHb; intro H;
[left|right]; constructor; auto.
Qed.

(* Decidability for the library order *)
Lemma le_gt_dec: forall n m:nat, {(le n m)}+{(gt n m)}.
Proof.
intros n m.
functional induction (leBool n m).
left; lia.
right; lia.
elim IHb; intro H; [left|right]; lia.
Qed.

End OrderDecidability.
Section EuclideanDivision.

Definition spec_res_nat_div_mod (a b:nat)(qr:nat*nat) :=
  match qr with
    (q,r) => (a = b*q + r) /\ r < b
  end.

Definition nat_div_mod:
 forall a b:nat, not(b=0) -> {qr:nat*nat | spec_res_nat_div_mod a b qr}.
Proof.
intros a b H.
induction a.
exists (0,0); unfold spec_res_nat_div_mod; lia.
elim IHa.
unfold spec_res_nat_div_mod.
intros qr I.
destruct qr as [q r].
elim (lt_dec r (pred b)); intro J.
exists (q, S r); lia.
exists (S q, 0); lia.
Qed.

(* Extraction Language Haskell. *)
(* Extraction "natdivmod" nat_div_mod. *)
(*
module Natdivmod where

import qualified Prelude

__ :: any
__ = Prelude.error "Logical or arity value used"

data Nat =
   O
 | S Nat

nat_rect :: a1 -> (Nat -> a1 -> a1) -> Nat -> a1
nat_rect f f0 n =
  case n of {
   O -> f;
   S n0 -> f0 n0 (nat_rect f f0 n0)}

nat_rec :: a1 -> (Nat -> a1 -> a1) -> Nat -> a1
nat_rec =
  nat_rect

type Sig a = a
  -- singleton inductive, whose constructor was exist
  
sig_rect :: (a1 -> () -> a2) -> a1 -> a2
sig_rect f s =
  f s __

sig_rec :: (a1 -> () -> a2) -> a1 -> a2
sig_rec =
  sig_rect

sumbool_rect :: (() -> a1) -> (() -> a1) -> Prelude.Bool -> a1
sumbool_rect f f0 s =
  case s of {
   Prelude.True -> f __;
   Prelude.False -> f0 __}

sumbool_rec :: (() -> a1) -> (() -> a1) -> Prelude.Bool -> a1
sumbool_rec =
  sumbool_rect

pred :: Nat -> Nat
pred n =
  case n of {
   O -> n;
   S u -> u}

le_lt_dec :: Nat -> Nat -> Prelude.Bool
le_lt_dec n m =
  nat_rec (\_ -> Prelude.True) (\_ iHn m0 ->
    case m0 of {
     O -> Prelude.False;
     S n0 -> sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False) (iHn n0)})
    n m

le_gt_dec :: Nat -> Nat -> Prelude.Bool
le_gt_dec =
  le_lt_dec

le_dec :: Nat -> Nat -> Prelude.Bool
le_dec =
  le_gt_dec

lt_dec :: Nat -> Nat -> Prelude.Bool
lt_dec n m =
  le_dec (S n) m

nat_div_mod :: Nat -> Nat -> ((,) Nat Nat)
nat_div_mod a b =
  nat_rec ((,) O O) (\_ iHa ->
    sig_rec (\qr _ ->
      case qr of {
       (,) n n0 ->
        sumbool_rec (\_ -> (,) n (S n0)) (\_ -> (,) (S n) O)
          (lt_dec n0 (pred b))}) iHa) a
*)

End EuclideanDivision.
