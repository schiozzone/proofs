From CFPTT.inductive_definitions Require Import types.
From CFPTT.inductive_definitions Require Import booleans_and_arithmetic.
From CFPTT.inductive_definitions Require Import lists.

Require Import Coq.Bool.Bool. (*Check diff_false_true.*)

Section MirrorImage.

Fixpoint inverse (A: Set)(t: bintree A): bintree A :=
match t with
  leaf _ x => leaf A x
| tree _ x l r => tree A x (inverse A r) (inverse A l)
end.


End MirrorImage.
Section CompleteTreeLeafCount.

(* Height-indexed complete trees *)
Inductive ACom {A: Set}: nat -> Set :=
  acom_leaf: A -> ACom 0
| acom_node: forall n: nat, A -> ACom n -> ACom n -> ACom (S n).

(* Counting leaves *)
Fixpoint h {A: Set}(n: nat)(t: @ACom A n): nat :=
match t with
  acom_leaf _ => S O
| acom_node m _ l r => sum (h m l) (h m r)
end.

(* A complete tree of height n has 2^n leaves *)
Axiom potO : forall n : nat, pot (S n) 0 = 1.
Axiom potS : forall m: nat, pot 2 (S m) = sum (pot 2 m) (pot 2 m).
Lemma LACom (A: Set): forall n: nat, forall t: ACom n, @h A n t = pot 2 n.
Proof.
intros n t.
elim t. simpl. auto.
intros m a l H r I.
rewrite potS.
simpl. auto.
Qed.

End CompleteTreeLeafCount.
Section LongestPath.

(* Lemas y definiciones auxiliares *)
Fixpoint max_nat (n m:nat): nat :=
match n with
  O => m
| S p => match m with
    O => S p
  | S q => S (max_nat p q)
  end
end.
Lemma LMax1: forall n m: nat, leBool n m = true -> m = max_nat m n.
Proof.
induction n; destruct m; simpl; auto.
intro H.
absurd (false = true); auto.
Qed.
Lemma LMax2: forall n m: nat, leBool n m = false -> n = max_nat m n.
Proof.
induction n; destruct m; simpl; auto.
intro H.
absurd (false = true); auto.
Qed.

(* Height-indexed binary trees *)
Inductive AB {A: Set}: nat -> Set :=
  AB_empty: AB 0
| AB_node: forall n m: nat, A -> AB n -> AB m -> AB (S (max_nat n m)).

(* The leftmost longest path *)
Fixpoint camino {A: Set}(n: nat)(t: @AB A n): list A :=
match t with
  AB_empty => (nil A)
| AB_node n m a l r => cons A a (match leBool m n with
    true => camino n l
  | false => camino m r
  end)
end.

(* That path has length n *)
Lemma LAB (A: Set): forall n: nat, forall t: AB n, length A (@camino A n t) = n.
Proof.
intros n t; elim t.
simpl; auto.
intros m p a l H r I.
simpl.
case_eq (leBool p m); intro J.
rewrite H.
elim (LMax1 p m); auto.
rewrite I.
elim (LMax2 p m); auto.
Qed.

End LongestPath.
