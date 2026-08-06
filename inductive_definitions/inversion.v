Section InversionOnOrderAndMembership.

Inductive LE: nat -> nat -> Prop :=
  Le_O: forall n:nat, LE 0 n
| Le_S: forall n m:nat, LE n m -> LE (S n) (S m).

Inductive Mem (A:Set) (a:A): list A -> Prop :=
  here: forall x:list A, Mem A a (cons a x)
| there: forall x:list A, Mem A a x -> 
     forall b:A, Mem A a (cons b x).

Theorem not_sn_le_o: forall n:nat, ~ LE (S n) O.
Proof.
intros n H.
inversion H.
Qed.

Theorem nil_empty {A:Set}: forall a:A, ~ Mem A a nil.
Proof.
intros a H.
inversion H.
Qed.

Theorem not_4_le_3: ~ LE 4 3.
Proof.
intro H.
repeat (inversion_clear H;inversion_clear H0).
Qed.

Theorem not_sn_le_n: forall n:nat, ~ LE (S n) n.
Proof.
intros n H.
induction n.
inversion H.
apply IHn.
inversion H.
exact H2.
Qed.

Theorem transitive_le: forall n m p:nat, LE n m -> LE m p -> LE n p.
Proof.
induction n; intros.
apply (Le_O p).
inversion_clear H in H0. (* REVISAR *)
inversion_clear H0.
apply Le_S.
apply (IHn m0 m1); assumption.
Qed.

(*Theorem mem_concat: forall a:A, forall l s:list A, Mem a l -> Mem a (l ++ s).*)

End InversionOnOrderAndMembership.
Section BinaryTreeDeletion.

Variable A: Set.

Inductive AB: Set :=
  null: AB
| cons: A -> AB -> AB -> AB.

Inductive Pertenece: A -> AB -> Prop :=
  nodo_pert: forall a:A, forall l r:AB, Pertenece a (cons a l r)
| hoja_pert: forall a b:A, forall l r:AB, (Pertenece a l \/ Pertenece a r) -> Pertenece a (cons b l r).

Parameter eqGen: A->A->bool.

Fixpoint Borrar (t:AB)(x:A): AB :=
  match t with
    null => null
  | cons a l r => match (eqGen x a) with
      true => null
    | false => cons a (Borrar l x) (Borrar r x)
    end
  end.

Axiom eqGen1: forall x:A, ~(eqGen x x)=false.

Lemma BorrarNoPertenece: forall (t:AB)(x:A), ~(Pertenece x (Borrar t x)).
Proof.
(* Caso t es null *)
induction t.
simpl. intros a H.
inversion H.
(* Caso t es cons *)
simpl. intros b.
case_eq (eqGen b a); intros I H.
(* Caso a=b *)
inversion H.
(* Caso a<>b *)
inversion H in I.
elim (eqGen1 a); assumption.
elim H2; [apply IHt1 | apply IHt2].
Qed.

Inductive SinRepetidos: AB -> Prop :=
  null_sr: SinRepetidos null
| cons_sr: forall a:A, forall l r:AB,
    SinRepetidos l  -> SinRepetidos r ->
    ~(Pertenece a l) -> ~(Pertenece a r) ->
    SinRepetidos (cons a l r).

End BinaryTreeDeletion.
