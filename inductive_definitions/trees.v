From proofs.inductive_definitions Require Import types.
From proofs.inductive_definitions Require Import booleans_and_arithmetic.
From proofs.inductive_definitions Require Import lists.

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
Inductive CompleteTree {A: Set}: nat -> Set :=
  ctree_leaf: A -> CompleteTree 0
| ctree_node: forall n: nat, A -> CompleteTree n -> CompleteTree n -> CompleteTree (S n).

(* Counting leaves *)
Fixpoint h {A: Set}(n: nat)(t: @CompleteTree A n): nat :=
match t with
  ctree_leaf _ => S O
| ctree_node m _ l r => sum (h m l) (h m r)
end.

(* A complete tree of height n has 2^n leaves *)
Axiom pow_0 : forall n : nat, pot (S n) 0 = 1.
Axiom pow_succ_double : forall m: nat, pot 2 (S m) = sum (pot 2 m) (pot 2 m).
Lemma leaf_count_is_pow2 (A: Set): forall n: nat, forall t: CompleteTree n, @h A n t = pot 2 n.
Proof.
intros n t.
elim t. simpl. auto.
intros m a l H r I.
rewrite pow_succ_double.
simpl. auto.
Qed.

End CompleteTreeLeafCount.
Section LongestPath.

(* auxiliary lemmas and definitions *)
Fixpoint max_nat (n m:nat): nat :=
match n with
  O => m
| S p => match m with
    O => S p
  | S q => S (max_nat p q)
  end
end.
Lemma max_nat_left: forall n m: nat, leBool n m = true -> m = max_nat m n.
Proof.
induction n; destruct m; simpl; auto.
intro H.
absurd (false = true); auto.
Qed.
Lemma max_nat_right: forall n m: nat, leBool n m = false -> n = max_nat m n.
Proof.
induction n; destruct m; simpl; auto.
intro H.
absurd (false = true); auto.
Qed.

(* Height-indexed binary trees *)
Inductive HeightTree {A: Set}: nat -> Set :=
  htree_empty: HeightTree 0
| htree_node: forall n m: nat, A -> HeightTree n -> HeightTree m -> HeightTree (S (max_nat n m)).

(* The leftmost longest path *)
Fixpoint path {A: Set}(n: nat)(t: @HeightTree A n): list A :=
match t with
  htree_empty => (nil A)
| htree_node n m a l r => cons A a (match leBool m n with
    true => path n l
  | false => path m r
  end)
end.

(* That path has length n *)
Lemma path_length (A: Set): forall n: nat, forall t: HeightTree n, length A (@path A n t) = n.
Proof.
intros n t; elim t.
simpl; auto.
intros m p a l H r I.
simpl.
case_eq (leBool p m); intro J.
rewrite H.
elim (max_nat_left p m); auto.
rewrite I.
elim (max_nat_right p m); auto.
Qed.

End LongestPath.
