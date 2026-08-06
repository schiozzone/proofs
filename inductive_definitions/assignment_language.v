Require Export Arith.
Require Import Coq.Bool.BoolEq.

Section AssignmentLanguage.
 
Definition Var := nat.
Definition Value := nat.
 
Inductive Instr : Set :=
| instr_ass: Var -> Value -> Instr
| instr_seq: Instr -> Instr -> Instr
| instr_if: Var -> Value -> Instr -> Instr -> Instr.

Definition Memory := Var -> Value.

Definition lookup (m : Memory) (v : Var) : Value := 
m v.
 
Definition update (m : Memory) (v : Var) (w : Value) : Memory :=
fun (x: Var) => match (x =? v) with
  true => w
| false => m x
end.
 
Inductive Execute : Memory -> Instr -> Memory -> Prop :=
  xAss: forall v:Var, forall n:Value, forall d:Memory,
    Execute d (instr_ass v n) (update d v n)
| xSeq: forall i1 i2:Instr, forall d1 d2 d3:Memory,
    Execute d1 i1 d2 -> Execute d2 i2 d3 -> Execute d1 (instr_seq i1 i2) d3
| xIfT: forall v:Var, forall n:Value, forall d1 d2:Memory, forall i1 i2:Instr,
    lookup d1 v = n -> Execute d1 i1 d2 -> Execute d1 (instr_if v n i1 i2) d2
| xIfF: forall v:Var, forall n:Value, forall d1 d2:Memory, forall i1 i2:Instr,
    lookup d1 v <> n -> Execute d1 i2 d2 -> Execute d1 (instr_if v n i1 i2) d2
.


Lemma if_false_branch: forall (m1 m2:Memory)(v:Var) (val:Value) (I1 I2:Instr),
  lookup m1 v <> val -> Execute m1 (instr_if v val I1 I2) m2 -> Execute m1 I2 m2.
Proof.
intros.
inversion_clear H0.
contradiction.
auto.
Qed.

Lemma nat_eqb_refl: forall v1:Var, v1 =? v1 = true.
Proof.
symmetry; apply beq_eq_true; auto; induction x; auto.
Qed.

Lemma nat_eqb_neq: forall v1 v2:Var, v1 <> v2 -> v1 =? v2 = false.
Proof.
intros v1 v2 INEQ;
symmetry; apply (not_eq_false_beq nat Nat.eqb); auto;
induction x; induction y; intro; auto;
unfold Nat.eqb in H; inversion H.
Qed.

Lemma seq_then_if_false: forall (m1 m2 m3:Memory)(v1 v2:Var) (val:Value) (I1 I2:Instr),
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
cut (v2 =? v2 = true); auto using nat_eqb_refl.
intro V2_EQ. rewrite V2_EQ.
cut (v1 =? v2 = false); auto using nat_eqb_neq.
intro INEQ. rewrite INEQ.
inversion_clear H1.
unfold update.
cut (v1 =? v1 = true); auto using nat_eqb_refl.
intro V1_EQ. rewrite V1_EQ.
auto.
Qed.
 
End AssignmentLanguage.
