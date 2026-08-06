Require Export List.
Require Export Arith.

Section ListRemoval.

Fixpoint eliminar (z:nat) (l:list nat) {struct l} : list nat :=
match l with
| nil => nil
| cons x t => match (Nat.eqb z x) with
  | true => t
  | false => cons x (eliminar z t)
  end
end.


Fixpoint pertenece (z:nat) (l:list nat) {struct l} : bool :=
match l with
| nil => false
| cons x t => match (Nat.eqb z x) with
  | true => true
  | false => pertenece z t
  end
end.


Lemma L1_1: forall (A:Set) (l:list A) (x:A), l <> x::l.
Proof.
intros A l x.
induction l.
discriminate.
intro H.
inversion H.
contradiction.
Qed.


Lemma L1_2: forall (l:list nat) (x:nat), 
  pertenece x l = true -> eliminar x l <> l.
Proof.
intros l x H.
induction l.
- inversion H.
- simpl.
  case_eq (x =? a); intro BEQ.
  { apply L1_1. }
  intro I.
  inversion I.
  revert H1.
  apply IHl.
  inversion H.
  rewrite BEQ.
  reflexivity.
Qed.


End ListRemoval.
