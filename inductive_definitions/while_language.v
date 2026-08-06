From CFPTT.inductive_definitions Require Import boolean_expressions.

Require Import Coq.Init.Nat.
Require Import Setoid.

Section SyntaxAndMemory.

(* Abstract syntax *)
Inductive Instr: Set :=
  i_skip: Instr
| i_def: Var -> BoolExpr -> Instr
| i_if: BoolExpr -> Instr -> Instr -> Instr
| i_while: BoolExpr -> Instr -> Instr
| i_repeat: nat -> Instr -> Instr
| i_block: LInstr -> Instr
with LInstr: Set :=
  li_empty: LInstr
| li_cons: Instr -> LInstr -> LInstr.

(* Sequencing notation, and two sample programs *)
Notation "i ; li" := (li_cons i li) (at level 100, right associativity).

Variable v1 v2 aux: Var.

Definition PP: Instr := i_block (
  i_def v1 (be_bool true);
  i_def v2 (be_not (be_var v1));
  li_empty
).

Definition swap: Instr := i_block (
  i_def aux (be_var v1);
  i_def v1 (be_var v2);
  i_def v2 (be_var aux);
  li_empty
).

(* Memory update *)
Definition update: Memoria -> Var -> Valor -> Memoria :=
fun d:Memoria => fun v:Var => fun w:Valor =>
  fun n:Var => match eqb v n with
    true => w
  | false => d n
  end.

(* Teorema auxiliar *)
(* En la librería estandar hay una versión para bool (eqb_reflx) pero no ví para nat *)
Theorem eq_nat_reflx: forall n:nat, eqb n n = true.
Proof.
induction n; simpl; auto.
Qed.
(* En la librería estandar hay una versión para bool (eqb_prop) pero no ví para nat *)
Axiom eq_nat_prop: forall n m:nat, eqb n m = true -> n = m.

(* Reading back an updated variable *)
Theorem e64: forall d:Memoria, forall v:Var, forall w:Valor, lookup (update d v w) v = w.
Proof.
intros d v w.
compute.
rewrite eq_nat_reflx.
auto.
Qed.

(* Update leaves other variables untouched *)
Theorem e65: forall d:Memoria, forall v v':Var, forall w:Valor, v <> v' -> lookup (update d v w) v' = lookup d v'.
Proof.
intros d v v' w IEQ.
compute.
induction eqb eqn:EQ; auto.
absurd (v=v'); auto.
apply eq_nat_prop; auto.
Qed.

End SyntaxAndMemory.
Section OperationalSemantics.
(* Traigo de la sección anterior: *)
Notation "i ; li" := (li_cons i li) (at level 100, right associativity).

(* Big-step operational semantics *)
Inductive Execute: Instr -> Memoria -> Memoria -> Prop :=
  xAss: forall (d:Memoria)(e:BoolExpr)(w:Valor)(v:Var),
    BEval e d w -> Execute (i_def v e) d (update d v w)
| xSkip: forall d:Memoria,
    Execute i_skip d d
| xIFthen: forall (d d1:Memoria)(c:BoolExpr)(p1 p2:Instr),
    BEval c d true -> Execute p1 d d1 -> Execute (i_if c p1 p2) d d1
| xIFelse: forall (d d2:Memoria)(c:BoolExpr)(p1 p2:Instr),
    BEval c d false -> Execute p2 d d2 -> Execute (i_if c p1 p2) d d2
| xWhileTrue: forall (d d1 d2:Memoria)(c:BoolExpr)(p:Instr),
    BEval c d true -> Execute p d d1 -> Execute (i_while c p) d1 d2 -> Execute (i_while c p) d d2
| xWhileFalse: forall (d:Memoria)(c:BoolExpr)(p:Instr),
    BEval c d false -> Execute (i_while c p) d d
| xRepeat0: forall (d:Memoria)(i:Instr),
    Execute (i_repeat 0 i) d d
| xRepeatS: forall (d1 d2 d3:Memoria)(i:Instr)(n:nat),
    Execute i d1 d2 -> Execute (i_repeat n i) d2 d3 -> Execute (i_repeat (S n) i) d1 d3
| xBeginEnd: forall (d d1:Memoria)(p:LInstr),
    ExecuteL p d d1 -> Execute (i_block p) d d1
with ExecuteL: LInstr -> Memoria -> Memoria -> Prop :=
  xEmptyBlock: forall d:Memoria,
    ExecuteL li_empty d d
| xNext: forall (d d1 d2:Memoria)(i:Instr)(li:LInstr),
    Execute i d d1 -> ExecuteL li d1 d2 -> ExecuteL (li_cons i li) d d2.

(* Negating the guard swaps the branches *)
Theorem e72: forall (d d':Memoria)(c:BoolExpr)(e1 e2:Instr),
  Execute (i_if (be_not c) e1 e2) d d' -> Execute (i_if c e2 e1) d d'.
Proof.
intros d d' c e1 e2 H;
inversion H; inversion H5; [apply xIFelse | apply xIFthen]; auto.
Qed.

(* A false guard leaves memory unchanged *)
Theorem e73: forall (d d':Memoria)(p:Instr),
  Execute (i_while (be_bool false) p) d d' -> d = d'.
Proof.
intros d d' p H; inversion H; auto; inversion H2.
Qed.

(* Unfolding a while loop once *)
Theorem e74: forall (d d':Memoria)(c:BoolExpr)(p:Instr),
  ExecuteL (i_if c p i_skip ; i_while c p ; li_empty) d d' -> Execute (i_while c p) d d'.
Proof.
intros d d' c p H;
inversion_clear H;
inversion_clear H1;
inversion_clear H2 in H;
inversion H0.
apply (xWhileTrue d d1 d'); auto.
inversion_clear H7; auto.
Qed.

(* Unfolding a repeat once *)
Theorem e75: forall (d1 d2:Memoria)(n:nat)(i:Instr),
  ExecuteL (i ; i_repeat n i ; li_empty) d1 d2 -> Execute (i_repeat (S n) i) d1 d2.
Proof.
intros d1 d2 n i H;
inversion_clear H;
inversion_clear H1;
inversion_clear H2 in H;
apply (xRepeatS d1 d0 d2); auto.
Qed.

(* Repeat counts add *)
Theorem e76: forall (n1 n2:nat)(d1 d2 d3:Memoria)(i:Instr),
  Execute (i_repeat n1 i) d1 d2 -> Execute (i_repeat n2 i) d2 d3 -> Execute (i_repeat (add n1 n2) i) d1 d3.
Proof.
induction n1; intros n2 d1 d2 d3 i H I.
inversion_clear H; auto.
inversion_clear H; simpl;
apply (xRepeatS d1 d4 d3); auto;
apply (IHn1 n2 d4 d2 d3); auto.
Qed.

(* The sample program sets v1 true and v2 false *)
Theorem e77: forall (d d1:Memoria)(v1 v2:Var),
  v1 <> v2 -> Execute (PP v1 v2) d d1 -> BEval (be_var v1) d1 true /\ BEval (be_var v2) d1 false.
Proof.
intros d d1 v1 v2 IEQ H; inversion_clear H; inversion_clear H0; inversion_clear H1; inversion_clear H2 in H0.
split; inversion_clear H0; inversion_clear H in H1; inversion_clear H0 in H1.
cut (lookup (update (update d v1 true) v2 w) v1 = true).
intro; rewrite <- H at 2; apply evar.
cut (lookup (update d v1 true) v1 = true).
intro; rewrite <- H at 2; apply (e65 (update d v1 true) v2 v1 w); auto.
apply e64.
(* split *)
cut (lookup (update (update d v1 true) v2 w) v2 = false).
intro; rewrite <- H; apply evar.
cut (w = false).
intro; rewrite <- H; apply e64.
inversion H1; auto; inversion H0; symmetry; apply e64.
Qed.

End OperationalSemantics.