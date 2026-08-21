From proofs.program_proofs Require Import specifications_and_extraction.

Require Import Coq.Arith.Wf_nat.
Require Import Coq.Wellfounded.Inverse_Image.
Require Export Arith.

Section SubtreeOrder.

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

End SubtreeOrder.
Section ExpressionSizeOrder.

(* A size measure on expressions *)
Fixpoint size (e:BoolExpr): nat :=
match e with
  bbool _ => 0
| band l r => S (max (size l) (size r))
| bnot e => S (size e)
end.

Definition elt (e1 e2:BoolExpr) := size e1 < size e2.

(* The induced order is well founded *)
Lemma well_founded_elt: well_founded elt.
Proof.
exact (well_founded_ltof BoolExpr size).
Qed.

End ExpressionSizeOrder.
