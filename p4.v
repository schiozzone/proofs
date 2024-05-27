(* Practico 4 *)

Section Ejercicio1.

(* Parte 1 *)
Inductive list (X:Set): Set :=
  nil: list X
| cons: X -> list X -> list X.

Inductive bintree (X:Set): Set :=
  leaf: X -> bintree X
| tree: X -> bintree X -> bintree X -> bintree X.

(* Parte 2 *)
Inductive Array (X:Set): nat -> Set :=
  empty: Array X 0
| add: forall n:nat, X -> Array X n -> Array X (S n).

Inductive Matrix (X:Set): nat -> nat -> Set :=
  single_col: forall n:nat, Array X n -> Matrix X n 1
| add_col: forall n m:nat, Matrix X n m -> Array X n -> Matrix X n (S m).

(* Parte 3 *)
Inductive leq: nat -> nat -> Prop :=
  leq0: forall n:nat, leq 0 n
| leqn: forall n m:nat, leq n m -> leq (S n) (S m).

(* Parte 4 *)
Inductive eq_list (A:Set): list A -> list A -> Prop :=
  nils: eq_list A (nil A) (nil A)
| other: forall x y:A, forall a b:list A,
    (x = y) /\ (eq_list A a b) ->
    eq_list A (cons A x a) (cons A y b).

(* Parte 5 *)
Inductive sorted (A:Set)(R:A->A->Prop): list A -> Prop :=
  sorted_nil: sorted A R (nil A)
| sorted_one: forall x:A, sorted A R (cons A x (nil A))
| sorted_two: forall x y:A, forall l:list A,
  (R x y) /\ (sorted A R (cons A y l)) ->
  sorted A R (cons A x (cons A y l)).

(* Parte 6 *)
Inductive mirror (A:Set): bintree A -> bintree A -> Prop :=
  mirror_leaf: forall a:A, mirror A (leaf A a) (leaf A a)
| mirror_tree: forall a:A, forall x1 y1 x2 y2:bintree A,
  (mirror A x1 x2) /\ (mirror A y1 y2) ->
  mirror A (tree A a x1 y1) (tree A a y2 x2).

(* Parte 7 *)
Inductive isomorfo (A:Set): bintree A -> bintree A -> Prop :=
  isomorfo_leaf: forall a b:A, isomorfo A (leaf A a) (leaf A b)
| isomorfo_tree: forall a b:A, forall x1 x2 y1 y2:bintree A,
  (isomorfo A x1 x2) /\ (isomorfo A y1 y2) ->
  isomorfo A (tree A a x1 y1) (tree A b x2 y2).

(* Parte 8 *)
Inductive Gtree (A B:Set): Set :=
  hoja: A -> Gtree A B
| nodo: B -> foresta A B -> Gtree A B
with foresta (A B:Set): Set :=
  vacia: foresta A B
| agregar: foresta A B -> Gtree A B -> foresta A B.

End Ejercicio1.


Section Ejercicio2.

(* Parte 1 *)
Definition Or: bool -> bool -> bool :=
  fun a b:bool => match a with
    true => true
  | false => b
  end.

Definition And: bool -> bool -> bool :=
  fun a b:bool => match a with
    true => b
  | false => false
  end.

Definition Not: bool -> bool :=
  fun a:bool => match a with
    true => false
  | false => true
  end.

Definition Xor: bool -> bool -> bool :=
  fun a b:bool => match a with
    true => Not b
  | false => b
  end.

(* Parte 2*)
Definition is_nil (X:Set): list X -> Prop :=
  fun l:list X => match l with
    nil _ => True
  | cons _ _ _ => False
  end.

End Ejercicio2.


Section Ejercicio3.

Fixpoint sum (n m:nat){struct n}: nat :=
match n with
  O => m
| S p => S (sum p m)
end.

Fixpoint prod (n m:nat){struct n}: nat :=
match n with
  O => O
| S p => sum (prod p m) m
end.

Fixpoint pot (b e:nat){struct e}: nat :=
match e with
  O => S O
| S p => prod (pot b p) b
end.

Fixpoint leBool (n m:nat): bool :=
match n with
  O => true
| S a => match m with
    O => false
  | S b => leBool a b
  end
end.

End Ejercicio3.


Section Ejercicio4.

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

End Ejercicio4.


Section Ejercicio5.

Fixpoint inverse (A: Set)(t: bintree A): bintree A :=
match t with
  leaf _ x => leaf A x
| tree _ x l r => tree A x (inverse A r) (inverse A l)
end.

(* 5.2 no *)

End Ejercicio5.


Section Ejercicio6.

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

(* 6.3 no *)

End Ejercicio6.


Section Ejercicio7.

Inductive Exp (A:Set): Set :=
  exp_atomo: A -> Exp A
| exp_suma: Exp A -> Exp A -> Exp A
| exp_prod: Exp A -> Exp A -> Exp A
| exp_id: Exp A -> Exp A.

Fixpoint eval_exp_nat (e: Exp nat): nat :=
match e with
  exp_atomo _ n => n
| exp_suma _ e1 e2 => sum (eval_exp_nat e1) (eval_exp_nat e2)
| exp_prod _ e1 e2 => prod (eval_exp_nat e1) (eval_exp_nat e2)
| exp_id _ e1 => eval_exp_nat e1
end.

Fixpoint eval_exp_bool (e: Exp bool): bool :=
match e with
  exp_atomo _ n => n
| exp_suma _ e1 e2 => Or (eval_exp_bool e1) (eval_exp_bool e2)
| exp_prod _ e1 e2 => And (eval_exp_bool e1) (eval_exp_bool e2)
| exp_id _ e1 => Not (eval_exp_bool e1)
end.

End Ejercicio7.


Section Ejercicio8.

(* Parte 1 *)
Lemma LAndAsoc: forall a b c: bool, And (And a b) c = And a (And b c).
Proof.
destruct a; destruct b; destruct c;
compute; reflexivity.
Qed.

Lemma LAndConm: forall a b: bool, And a b = And b a.
Proof.
destruct a; destruct b;
compute; reflexivity.
Qed.

Lemma LOrAsoc: forall a b c: bool, Or (Or a b) c = Or a (Or b c).
Proof.
destruct a; destruct b; destruct c;
compute; reflexivity.
Qed.

Lemma LorConm: forall a b: bool, Or a b = Or b a.
Proof.
destruct a; destruct b;
compute; reflexivity.
Qed.

(* Parte 2 *)
Lemma LAnd: forall a b: bool, And a b = true <-> a = true /\ b = true.
Proof.
(* Genera los cuatro casos posibles *)
destruct a; destruct b; simpl;
(* Parte los <-> en dos goals cada uno *)
unfold iff; split;
(* Prueba 5 casos *)
intro H; auto;
(*intro H; try rewrite <- H; repeat split;*)
(* Prueba los otros 3 *)
elim H; auto.
(*elim H; intros I J; try rewrite <- I; try rewrite <- J; reflexivity.*)
Qed.

(* Parte 3 *)
Lemma LOr1: forall a b: bool, Or a b = false <-> a = false /\ b = false.
Proof.
intros a b; compute; case a; split; intro H; try split.
assumption.
case b; try assumption; try reflexivity.
elim H; intros I J; assumption.
reflexivity.
assumption.
elim H; intros I K; assumption.
Qed.

(* Parte 4 *)
Lemma LOr2: forall a b: bool, Or a b = true <-> a = true \/ b = true.
Proof.
intros a b; compute; case a; split; intro H.
left; reflexivity.
elim H; intro I; reflexivity.
right; assumption.
elim H; intro I.
case b. reflexivity. assumption.
assumption.
Qed.

Require Import Coq.Bool.Bool. (*Check diff_false_true .*)
(* Parte 5 *)
Lemma LXor: forall a b: bool, Xor a b = true <-> a <> b.
Proof.
intros a b; compute; case a; split.
case b; intros; absurd (false = true); auto.
case b; intros; auto; absurd (true = true); auto.
case b; intros; absurd (false = true); auto.
case b; intros; auto; absurd (false = false); auto.
Qed.

(* Parte 6 *)
Lemma LNot: forall b: bool, Not (Not b) = b.
Proof.
intro b; compute; case b; auto.
Qed.

End Ejercicio8.


Section Ejercicio9.

Lemma SumO: forall n: nat, sum n 0 = n /\ sum 0 n = n.
Proof.
intro n; elim n.
compute; auto.
intros m H; elim H; intros I J.
simpl; auto.
Qed.

Lemma SumS: forall n m: nat, sum n (S m) = sum (S n) m.
Proof.
intros n m; elim n.
simpl; auto.
simpl; intros p H; auto.
Qed.

Lemma SumAsoc: forall n m p: nat, sum n (sum m p) = sum (sum n m) p.
Proof.
intros n m p; elim n; simpl; auto.
Qed.

Lemma SumConm: forall n m: nat, sum n m = sum m n.
Proof.
intros n m; elim n.
simpl; auto.
intros p H.
rewrite SumS.
simpl.
auto.
Qed.

End Ejercicio9.


(* Ejercicio 10 no *)


Section Ejercicio11.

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

End Ejercicio11.


Section Ejercicio12.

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

End Ejercicio12.


Section Ejercicio13.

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

End Ejercicio13.


(* Ejercicio 14 no *)


(* Ejercicio 15 no *)


(* Ejercicio 16 no *)


Section Ejercicio17.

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

End Ejercicio17.


(* Ejercicio 18 no *)


(* Ejercicio 19 no *)


Section Ejercicio20.

(* Parte 1 *)
Inductive ACom {A: Set}: nat -> Set :=
  acom_leaf: A -> ACom 0
| acom_node: forall n: nat, A -> ACom n -> ACom n -> ACom (S n).

(* Parte 2 *)
Fixpoint h {A: Set}(n: nat)(t: @ACom A n): nat :=
match t with
  acom_leaf _ => S O
| acom_node m _ l r => sum (h m l) (h m r)
end.

(* Parte 3 *)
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

End Ejercicio20.


Section Ejercicio21.

(* Lemas y definiciones auxiliares *)
Require Import Coq.Bool.Bool. (*Check diff_false_true.*)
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

(* Parte 1 *)
Inductive AB {A: Set}: nat -> Set :=
  AB_empty: AB 0
| AB_node: forall n m: nat, A -> AB n -> AB m -> AB (S (max_nat n m)).

(* Parte 2 *)
Fixpoint camino {A: Set}(n: nat)(t: @AB A n): list A :=
match t with
  AB_empty => (nil A)
| AB_node n m a l r => cons A a (match leBool m n with
    true => camino n l
  | false => camino m r
  end)
end.

(* Parte 3 *)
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

End Ejercicio21.
