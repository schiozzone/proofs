Section InversionOnOrderAndMembership.

Inductive LE: nat -> nat -> Prop :=
  Le_O: forall n:nat, LE 0 n
| Le_S: forall n m:nat, LE n m -> LE (S n) (S m).

Inductive Mem (A:Set) (a:A): list A -> Prop :=
  here: forall x:list A, Mem A a (cons a x)
| there: forall x:list A, Mem A a x -> 
     forall b:A, Mem A a (cons b x).

Theorem not_le_succ_0: forall n:nat, ~ LE (S n) O.
Proof.
intros n H.
inversion H.
Qed.

Theorem not_mem_nil {A:Set}: forall a:A, ~ Mem A a nil.
Proof.
intros a H.
inversion H.
Qed.

Theorem not_le_4_3: ~ LE 4 3.
Proof.
intro H.
repeat (inversion_clear H;inversion_clear H0).
Qed.

Theorem not_le_succ_self: forall n:nat, ~ LE (S n) n.
Proof.
intros n H.
induction n.
inversion H.
apply IHn.
inversion H.
exact H2.
Qed.

Theorem le_trans: forall n m p:nat, LE n m -> LE m p -> LE n p.
Proof.
induction n; intros.
apply (Le_O p).
inversion_clear H in H0. (* REVIEW *)
inversion_clear H0.
apply Le_S.
apply (IHn m0 m1); assumption.
Qed.

(*Theorem mem_concat: forall a:A, forall l s:list A, Mem a l -> Mem a (l ++ s).*)

End InversionOnOrderAndMembership.
Section BinaryTreeDeletion.

Variable A: Set.

Inductive BinTree: Set :=
  null: BinTree
| cons: A -> BinTree -> BinTree -> BinTree.

Inductive Member: A -> BinTree -> Prop :=
  member_root: forall a:A, forall l r:BinTree, Member a (cons a l r)
| member_sub: forall a b:A, forall l r:BinTree, (Member a l \/ Member a r) -> Member a (cons b l r).

Parameter eqGen: A->A->bool.

Fixpoint prune (t:BinTree)(x:A): BinTree :=
  match t with
    null => null
  | cons a l r => match (eqGen x a) with
      true => null
    | false => cons a (prune l x) (prune r x)
    end
  end.

Axiom eqGen1: forall x:A, ~(eqGen x x)=false.

Lemma prune_removes_member: forall (t:BinTree)(x:A), ~(Member x (prune t x)).
Proof.
(* case: t is null *)
induction t.
simpl. intros a H.
inversion H.
(* case: t is cons *)
simpl. intros b.
case_eq (eqGen b a); intros I H.
(* case a = b *)
inversion H.
(* case a <> b *)
inversion H in I.
elim (eqGen1 a); assumption.
elim H2; [apply IHt1 | apply IHt2].
Qed.

Inductive NoDuplicates: BinTree -> Prop :=
  nodup_null: NoDuplicates null
| nodup_cons: forall a:A, forall l r:BinTree,
    NoDuplicates l  -> NoDuplicates r ->
    ~(Member a l) -> ~(Member a r) ->
    NoDuplicates (cons a l r).

End BinaryTreeDeletion.
