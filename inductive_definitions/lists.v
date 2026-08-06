From CFPTT.inductive_definitions Require Import types.
From CFPTT.inductive_definitions Require Import booleans_and_arithmetic.

Section ListFunctions.

Fixpoint length (A: Set)(l: list A): nat :=
match l with
  nil _ => O
| cons _ _ t => S (length A t)
end.


Fixpoint append (A: Set)(x y: list A): list A :=
match x with
  nil _ => y
| cons _ h t => cons A h (append A t y)
end.

Fixpoint reverse (A: Set)(l: list A): list A :=
match l with
  nil _ => l
| cons _ h t => append A (reverse A t) (cons A h (nil A))
end.

Fixpoint filter (A: Set)(P: A -> bool)(l: list A): list A :=
match l with
  nil _ => l
| cons _ h t => match (P h) with
    true => cons A h (filter A P t)
  | false => filter A P t
  end
end.

Fixpoint map (A B: Set)(F: A -> B)(l: list A): list B :=
match l with
  nil _ => nil B
| cons _ h t => cons B (F h) (map A B F t)
end.

Fixpoint exists_ (A: Set)(P: A -> bool)(l: list A): bool :=
match l with
  nil _ => false
| cons _ h t => match (P h) with
    true => true
  | false => exists_ A P t
  end
end.

End ListFunctions.
Section NaturalNumberLists.

Definition ListN := list nat.

Fixpoint nat_eq (n m: nat): bool :=
match n, n with
| O, O => true
| O, S _ | S _, O => false
| S x, S y => nat_eq x y
end.

Fixpoint member (n: nat)(l: ListN): bool :=
match l with
  nil _ => false
| cons _ h t => if nat_eq h n then true else member n t
end.

Fixpoint delete (l: ListN)(n: nat): ListN :=
match l with
  nil _ => nil nat
| cons _ h t => if nat_eq h n
  then delete t n
  else cons nat h (delete t n)
end.


End NaturalNumberLists.
Section LengthAndAppendLaws.

Lemma L1: forall (A: Set)(l: list A), append A l (nil A) = l.
Proof.
intros; elim l; auto.
intros x li H; simpl; rewrite H; auto.
Qed.

Lemma L2: forall (A: Set)(l: list A)(a: A), ~(cons A a l) = nil A.
Proof.
intros; simplify_eq.
Qed.

Lemma L3: forall (A: Set)(l m: list A)(a: A), cons A a (append A l m) = append A (cons A a l) m.
Proof.
intros; simpl; auto.
Qed.

Lemma L4: forall (A: Set)(l m: list A), length A (append A l m) = sum (length A l) (length A m).
Proof.
intros; elim l; try intros x s H; simpl; auto.
Qed.

Lemma L5: forall (A: Set)(l: list A), length A (reverse A l) = length A l.
Proof.
intros; elim l; auto.
intros x s H.
simpl. rewrite L4. rewrite H. simpl. 
rewrite SumS.
elim (SumO (S (length A s))). auto.
Qed.

End LengthAndAppendLaws.
Section MapFilterAppendLaws.

Lemma L7: forall (A B: Set)(l m: list A)(f: A -> B),
  map A B f (append A l m) = append B (map A B f l) (map A B f m).
Proof.
intros; elim l; simpl; auto.
intros x s H; rewrite H; auto.
Qed.

Lemma L8: forall (A: Set)(l m: list A)(P: A -> bool),
  filter A P (append A l m) = append A (filter A P l) (filter A P m).
Proof.
intros; elim l; auto.
intros x s H. simpl.
case (P x); simpl; rewrite H; auto.
Qed.

Lemma L9: forall (A: Set)(l: list A)(P: A -> bool),
  filter A P (filter A P l) = filter A P l.
Proof.
intros; elim l; auto.
intros x s H. simpl.
case_eq (P x); intro; auto.
simpl. rewrite H0. rewrite H. auto.
Qed.

Lemma L10: forall (A: Set)(l m n: list A),
  append A l (append A m n) = append A (append A l m) n.
Proof.
intros; elim l; auto.
intros x s H; simpl; rewrite H; auto.
Qed.

End MapFilterAppendLaws.
Section FilterMapFusion.

Fixpoint filterMap (A B: Set)(P: B -> bool)(f: A -> B)(l: list A){struct l}: list B :=
match l with
  nil _ => nil B
| cons _ a l1 => match P (f a) with
    true => cons B (f a) (filterMap A B P f l1)
  | false => filterMap A B P f l1
  end
end.

Lemma FusionFilterMap: forall (A B: Set)(P: B -> bool)(f: A -> B)(l: list A),
  filter B P (map A B f l) = filterMap A B P f l.
Proof.
intros; elim l; auto.
intros x s H; simpl; rewrite H; auto.
Qed.

End FilterMapFusion.
Section SuffixRelation.

Inductive posfijo (A:Set): list A -> list A -> Prop :=
  nil_post: forall l: list A, posfijo A l l
| oth_post: forall l s: list A, forall a: A,
    posfijo A l s -> posfijo A l (cons A a s).

(* Uso +++ porque ++ ya existe *)
Notation  "l +++ s" := (append _ l s) (at level 50). 
Notation  "l << s" := (posfijo _ l s) (at level 50). 

Lemma LPosfijo1: forall (A: Set)(l1 l2 l3: list A), l2 = l3 +++ l1 -> l1 << l2.
Proof.
intros A l1 l2 l3 H; rewrite H; clear H;
induction l3; simpl; [apply nil_post | apply oth_post]; auto.
Qed.

Lemma LPosfijo2: forall (A: Set)(l1 l2: list A), l1 << l2 -> exists (l3: list A), l2 = l3 +++ l1.
Proof.
intros A l1 l2 H.
elim H.
intro l. exists (nil A). auto.
intros l s a I J.
elim J. intros x K.
exists (cons A a x).
rewrite K.
auto.
Qed.

Lemma LPosfijo3: forall (A: Set)(l1 l2: list A), l2 << (l1 +++ l2).
Proof.
intros A l1 l2.
elim l1. simpl. apply nil_post.
intros x l. apply oth_post.
Qed.

Fixpoint ultimo (A: Set)(l: list A){struct l}: list A :=
match l with
  nil _ => nil A
| cons _ _ t => match t with
    nil _ => l
  | cons _ _ _ => ultimo A t
  end
end.

Lemma LPosfijo4: forall (A: Set)(l: list A), (ultimo A l) << l.
Proof.
intros A l. elim l.
(* Caso: l vacia *)
simpl. apply nil_post.
intros x s H.
destruct s.
(* Caso: l tiene 1 elemento *)
simpl. apply nil_post.
(* Caso: l tiene 2 o más elementos *)
cut (ultimo A (cons A x (cons A a s)) = ultimo A (cons A a s)).
intro I. rewrite I. apply oth_post. auto.
(* cut *)
simpl. auto.
Qed.

End SuffixRelation.
