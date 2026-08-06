Require Export List.
Require Export Arith.

Section ListRemoval.

Fixpoint remove_first (z:nat) (l:list nat) {struct l} : list nat :=
match l with
| nil => nil
| cons x t => match (Nat.eqb z x) with
  | true => t
  | false => cons x (remove_first z t)
  end
end.


Fixpoint member (z:nat) (l:list nat) {struct l} : bool :=
match l with
| nil => false
| cons x t => match (Nat.eqb z x) with
  | true => true
  | false => member z t
  end
end.


Lemma cons_neq_self: forall (A:Set) (l:list A) (x:A), l <> x::l.
Proof.
intros A l x.
induction l.
discriminate.
intro H.
inversion H.
contradiction.
Qed.


Lemma remove_first_changes: forall (l:list nat) (x:nat), 
  member x l = true -> remove_first x l <> l.
Proof.
intros l x H.
induction l.
- inversion H.
- simpl.
  case_eq (x =? a); intro BEQ.
  { apply cons_neq_self. }
  intro I.
  inversion I.
  revert H1.
  apply IHl.
  inversion H.
  rewrite BEQ.
  reflexivity.
Qed.


End ListRemoval.
