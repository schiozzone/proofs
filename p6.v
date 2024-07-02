(* Practico 6 *)

Require Import Coq.extraction.ExtrHaskellBasic.
Require Import FunInd.
Require Import Coq.Arith.Wf_nat.
Require Import Coq.Wellfounded.Inverse_Image.
Require Import Lia.
Require Import Coq.Arith.Compare_dec.

Section Ejercicio1.

Lemma predspec: forall n:nat, {m:nat | n = 0 /\ m = 0 \/ n = S m}.
Proof.
intro n.
exists (pred n).
case n.
left; auto.
intro m; right; auto.
Qed.

(* Extraction Language Haskell. *)
(* Extraction "predecesor" predspec. *)
(*
module Predecesor where

import qualified Prelude

data Nat =
   O
 | S Nat

type Sig a = a
  -- singleton inductive, whose constructor was exist
  
pred :: Nat -> Nat
pred n =
  case n of {
   O -> n;
   S u -> u}

predspec :: Nat -> Nat
predspec =
  pred
*)

End Ejercicio1.


Section Ejercicio2.

(* Sin hacer *)
(* Requiere las definiciones del práctico 4 *)

End Ejercicio2.


Section Ejercicio3.

Definition Value := bool.
 
Inductive BoolExpr : Set :=
 | bbool : bool -> BoolExpr
 | band : BoolExpr -> BoolExpr -> BoolExpr
 | bnot : BoolExpr -> BoolExpr.

Inductive BEval : BoolExpr -> Value -> Prop :=
 | ebool : forall b : bool, BEval (bbool b) (b:Value)
 | eandl : forall e1 e2 : BoolExpr, BEval e1 false -> BEval (band e1 e2) false
 | eandr : forall e1 e2 : BoolExpr, BEval e2 false -> BEval (band e1 e2) false
 | eandrl : forall e1 e2 : BoolExpr,
 BEval e1 true -> BEval e2 true -> BEval (band e1 e2) true
 | enott : forall e : BoolExpr, BEval e true -> BEval (bnot e) false
 | enotf : forall e : BoolExpr, BEval e false -> BEval (bnot e) true.

Fixpoint beval1 (e : BoolExpr) : Value :=
  match e with
  | bbool b => b
  | band e1 e2 =>
    match beval1 e1, beval1 e2 with
    | true, true => true
    | _, _ => false
    end
  | bnot e1 => if beval1 e1 then false else true
  end.

Fixpoint beval2 (e : BoolExpr) : Value :=
  match e with
  | bbool b => b
  | band e1 e2 => match beval2 e1 with
    | false => false
    | _ => beval2 e2
    end
  | bnot e1 => if beval2 e1 then false else true
  end.

(* Parte 1 *)
Lemma beval1C: forall e:BoolExpr, {b:Value |(BEval e b)}.
Proof.
intro e.
exists (beval1 e).
induction e.
(* be_bool *)
case b; simpl; constructor.
(* be_and *)
simpl. case_eq (beval1 e1); intro EQ1; rewrite EQ1 in IHe1.
case_eq (beval1 e2); intro EQ2; rewrite EQ2 in IHe2.
apply eandrl; auto.
apply eandr; auto.
apply eandl; auto.
(* be_not *)
simpl; case_eq (beval1 e); intro EQ; simpl; rewrite EQ in IHe.
apply enott; auto.
apply enotf; auto.
Qed.

Lemma beval2C: forall e:BoolExpr, {b:Value |(BEval e b)}.
Proof.
intro e.
exists (beval2 e).
induction e.
(* be_bool *)
case b; simpl; constructor.
(* be_and *)
simpl. case_eq (beval2 e1); intro EQ1; rewrite EQ1 in IHe1.
case_eq (beval2 e2); intro EQ2; rewrite EQ2 in IHe2.
apply eandrl; auto.
apply eandr; auto.
apply eandl; auto.
(* be_not *)
simpl; case_eq (beval2 e); intro EQ; simpl; rewrite EQ in IHe.
apply enott; auto.
apply enotf; auto.
Qed.

(* Parte 2 *)
Hint Constructors BEval: core.

Lemma beval1C_hint: forall e:BoolExpr, {b:Value |(BEval e b)}. 
Proof.
intro e.
exists (beval1 e).
induction e.
auto.
simpl; case_eq (beval1 e1); intro EQ1; rewrite EQ1 in IHe1; auto;
case_eq (beval1 e2); intro EQ2; rewrite EQ2 in IHe2; auto.
simpl; case_eq (beval1 e); intro EQ; rewrite EQ in IHe; auto.
Qed.

Lemma beval2C_hint: forall e:BoolExpr, {b:Value |(BEval e b)}.
Proof.
intro e.
exists (beval2 e).
induction e.
auto.
simpl; case_eq (beval2 e1); intro EQ1; rewrite EQ1 in IHe1; auto;
case_eq (beval2 e2); intro EQ2; rewrite EQ2 in IHe2; auto.
simpl; case_eq (beval2 e); intro EQ; rewrite EQ in IHe; auto.
Qed.

(* Parte 3 *)
(* Extraction Language Haskell. *)
(* Extraction "beval" beval1C beval2C. *)
(*
module Beval where

import qualified Prelude

type Sig a = a
  -- singleton inductive, whose constructor was exist
  
type Value = Prelude.Bool

data BoolExpr =
   Bbool Prelude.Bool
 | Band BoolExpr BoolExpr
 | Bnot BoolExpr

beval1 :: BoolExpr -> Value
beval1 e =
  case e of {
   Bbool b -> b;
   Band e1 e2 ->
    case beval1 e1 of {
     Prelude.True -> beval1 e2;
     Prelude.False -> Prelude.False};
   Bnot e1 ->
    case beval1 e1 of {
     Prelude.True -> Prelude.False;
     Prelude.False -> Prelude.True}}

beval2 :: BoolExpr -> Value
beval2 e =
  case e of {
   Bbool b -> b;
   Band e1 e2 ->
    case beval2 e1 of {
     Prelude.True -> beval2 e2;
     Prelude.False -> Prelude.False};
   Bnot e1 ->
    case beval2 e1 of {
     Prelude.True -> Prelude.False;
     Prelude.False -> Prelude.True}}

beval1C :: BoolExpr -> Value
beval1C =
  beval1

beval2C :: BoolExpr -> Value
beval2C =
  beval2
*)

(* Parte 4 *)
(* Se logra usando Require Import Coq.extraction.ExtrHaskellBasic. *)
(* O con Extract Inductive bool => "Prelude.Bool" [ "Prelude.True" "Prelude.False" ]. *)

End Ejercicio3.


Section Ejercicio4.

(* Sin hacer *)

End Ejercicio4.


Section Ejercicio5.

(* Parte 1 *)
Inductive Le: nat -> nat -> Prop :=
  Le_0: forall n:nat, Le 0 n
| Le_Sn: forall n m:nat, Le n m -> Le (S n) (S m).

Inductive Gt: nat -> nat -> Prop :=
  Gt_0: forall n:nat, Gt (S n) 0
| Gt_Sn: forall n m:nat, Gt n m -> Gt (S n) (S m).

(* Parte 2 *)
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

(* Parte 3 *)
Lemma le_gt_dec: forall n m:nat, {(le n m)}+{(gt n m)}.
Proof.
intros n m.
functional induction (leBool n m).
left; lia.
right; lia.
elim IHb; intro H; [left|right]; lia.
Qed.

End Ejercicio5.


Section Ejercicio6.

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

End Ejercicio6.


Section Ejercicio7.

Inductive tree (A:Set) : Set :=
  leaf : tree A
| node : A -> tree A -> tree A -> tree A.

Inductive tree_sub (A:Set) (t:tree A) : tree A -> Prop :=
  tree_sub1 : forall (t':tree A)(x:A), tree_sub A t (node A x t t')
| tree_sub2 : forall (t':tree A)(x:A), tree_sub A t (node A x t' t).

Theorem well_founded_tree_sub : forall A:Set, well_founded (tree_sub A).
Proof.
unfold well_founded.
induction a;
constructor;
intros;
inversion H;
auto.
Qed.

End Ejercicio7.


Section Ejercicio8.

(* Parte 1 *)
Fixpoint size (e:BoolExpr): nat :=
match e with
  bbool _ => 0
| band l r => S (max (size l) (size r))
| bnot e => S (size e)
end.

Definition elt (e1 e2:BoolExpr) := size e1 < size e2.

(* Parte 2 *)
Lemma well_founded_elt: well_founded elt.
Proof.
exact (well_founded_ltof BoolExpr size).
Qed.

End Ejercicio8.


Section Ejercicio9.

(* Sin hacer *)

End Ejercicio9.
