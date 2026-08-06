Require Import Coq.extraction.ExtrHaskellBasic.
Require Export List.
Require Import Bool.

Section PredecessorSpecification.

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

End PredecessorSpecification.
Section EvaluatorCorrectness.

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

(* Correctness of both evaluators against the specification *)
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

(* The same, with the constructors registered as hints *)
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

(* Extraction to Haskell *)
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

(* Extracting bool as Haskell Bool *)
(* Se logra usando Require Import Coq.extraction.ExtrHaskellBasic. *)
(* O con Extract Inductive bool => "Prelude.Bool" [ "Prelude.True" "Prelude.False" ]. *)

End EvaluatorCorrectness.
Section PointwiseDistinctLists.

Inductive distintas (A:Set) : list A -> list A -> Prop :=
  dis_nil: distintas A nil nil
| dis_cons: forall x y:A, forall l r:list A, x <> y -> distintas A l r ->
    distintas A (cons x l) (cons y r).

Hint Constructors distintas.


Lemma L2: forall (l1:list bool), 
  { l2: list bool | distintas bool l1 l2 }.
Proof.
intro l.
induction l.
exists nil.
auto.
destruct IHl as [r].
destruct a.
exists (false :: r).
apply dis_cons; apply diff_true_false || auto.
exists (true :: r).
apply dis_cons; apply diff_false_true || auto.
Qed.

End PointwiseDistinctLists.

(*Extraction Language Haskell.*)
(*Extraction "bool_flip" L2.*)
