(* Parcial *)

Require Export List.

Require Import Lia.

Require Export Arith.
Print beq_nat.


Section Problema1.

Fixpoint eliminar (z:nat) (l:list nat) {struct l} : list nat :=
match l with
| nil => nil
| cons x t => match (beq_nat z x) with
  | true => t
  | false => cons x (eliminar z t)
  end
end.


Fixpoint pertenece (z:nat) (l:list nat) {struct l} : bool :=
match l with
| nil => false
| cons x t => match (beq_nat z x) with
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


End Problema1.

Require Import Bool.
Require Import Coq.extraction.ExtrHaskellBasic.

Section Problema2.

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

End Problema2.

(*Extraction Language Haskell.*)
(*Extraction "bool_flip" L2.*)

Require Import Coq.Bool.BoolEq.

Section Problema3.
 
Definition Var := nat.
Definition Valor := nat.
 
Inductive Instr : Set :=
| instr_ass: Var -> Valor -> Instr
| instr_seq: Instr -> Instr -> Instr
| instr_if: Var -> Valor -> Instr -> Instr -> Instr.

Definition Memoria := Var -> Valor.

Definition lookup (m : Memoria) (v : Var) : Valor := 
m v.
 
Definition update (m : Memoria) (v : Var) (w : Valor) : Memoria :=
fun (x: Var) => match (x =? v) with
  true => w
| false => m x
end.
 
Inductive Execute : Memoria -> Instr -> Memoria -> Prop :=
  xAss: forall v:Var, forall n:Valor, forall d:Memoria,
    Execute d (instr_ass v n) (update d v n)
| xSeq: forall i1 i2:Instr, forall d1 d2 d3:Memoria,
    Execute d1 i1 d2 -> Execute d2 i2 d3 -> Execute d1 (instr_seq i1 i2) d3
| xIfT: forall v:Var, forall n:Valor, forall d1 d2:Memoria, forall i1 i2:Instr,
    lookup d1 v = n -> Execute d1 i1 d2 -> Execute d1 (instr_if v n i1 i2) d2
| xIfF: forall v:Var, forall n:Valor, forall d1 d2:Memoria, forall i1 i2:Instr,
    lookup d1 v <> n -> Execute d1 i2 d2 -> Execute d1 (instr_if v n i1 i2) d2
.


Lemma L3_1: forall (m1 m2:Memoria)(v:Var) (val:Valor) (I1 I2:Instr),
  lookup m1 v <> val -> Execute m1 (instr_if v val I1 I2) m2 -> Execute m1 I2 m2.
Proof.
intros.
inversion_clear H0.
contradiction.
auto.
Qed.

Lemma L3_aux_1: forall v1:Var, v1 =? v1 = true.
Proof.
symmetry; apply beq_eq_true; auto; induction x; auto.
Qed.

Lemma L3_aux_2: forall v1 v2:Var, v1 <> v2 -> v1 =? v2 = false.
Proof.
intros v1 v2 INEQ;
symmetry; apply (not_eq_false_beq nat beq_nat); auto;
induction x; induction y; intro; auto;
unfold beq_nat in H; inversion H.
Qed.

Lemma L3_2: forall (m1 m2 m3:Memoria)(v1 v2:Var) (val:Valor) (I1 I2:Instr),
  v1 <> v2 ->
  Execute m1 (instr_seq (instr_ass v1 val) (instr_ass v2 (S val))) m2 ->
  Execute m2 I2 m3 ->
  Execute m2 (instr_if v2 (lookup m2 v1) I1 I2) m3.
Proof.
intros.
apply xIfF; auto. clear H1.
inversion_clear H0.
unfold lookup.
inversion_clear H2.
unfold update.
cut (v2 =? v2 = true); auto using L3_aux_1.
intro V2_EQ. rewrite V2_EQ.
cut (v1 =? v2 = false); auto using L3_aux_2.
intro INEQ. rewrite INEQ.
inversion_clear H1.
unfold update.
cut (v1 =? v1 = true); auto using L3_aux_1.
intro V1_EQ. rewrite V1_EQ.
auto.
Qed.
 
End Problema3.
