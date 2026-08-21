From proofs.inductive_definitions Require Import boolean_expressions.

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
Definition update: Memory -> Var -> Value -> Memory :=
fun d:Memory => fun v:Var => fun w:Value =>
  fun n:Var => match eqb v n with
    true => w
  | false => d n
  end.

(* Auxiliary theorem *)
(* the standard library has a bool version (eqb_reflx); I found none for nat *)
Theorem nat_eqb_refl: forall n:nat, eqb n n = true.
Proof.
induction n; simpl; auto.
Qed.
(* the standard library has a bool version (eqb_prop); I found none for nat *)
Axiom nat_eqb_eq: forall n m:nat, eqb n m = true -> n = m.

(* Reading back an updated variable *)
Theorem lookup_update_same: forall d:Memory, forall v:Var, forall w:Value, lookup (update d v w) v = w.
Proof.
intros d v w.
compute.
rewrite nat_eqb_refl.
auto.
Qed.

(* Update leaves other variables untouched *)
Theorem lookup_update_other: forall d:Memory, forall v v':Var, forall w:Value, v <> v' -> lookup (update d v w) v' = lookup d v'.
Proof.
intros d v v' w IEQ.
compute.
induction eqb eqn:EQ; auto.
absurd (v=v'); auto.
apply nat_eqb_eq; auto.
Qed.

End SyntaxAndMemory.
Section OperationalSemantics.
(* brought over from the section above: *)
Notation "i ; li" := (li_cons i li) (at level 100, right associativity).

(* Big-step operational semantics *)
Inductive Execute: Instr -> Memory -> Memory -> Prop :=
  xAss: forall (d:Memory)(e:BoolExpr)(w:Value)(v:Var),
    BEval e d w -> Execute (i_def v e) d (update d v w)
| xSkip: forall d:Memory,
    Execute i_skip d d
| xIFthen: forall (d d1:Memory)(c:BoolExpr)(p1 p2:Instr),
    BEval c d true -> Execute p1 d d1 -> Execute (i_if c p1 p2) d d1
| xIFelse: forall (d d2:Memory)(c:BoolExpr)(p1 p2:Instr),
    BEval c d false -> Execute p2 d d2 -> Execute (i_if c p1 p2) d d2
| xWhileTrue: forall (d d1 d2:Memory)(c:BoolExpr)(p:Instr),
    BEval c d true -> Execute p d d1 -> Execute (i_while c p) d1 d2 -> Execute (i_while c p) d d2
| xWhileFalse: forall (d:Memory)(c:BoolExpr)(p:Instr),
    BEval c d false -> Execute (i_while c p) d d
| xRepeat0: forall (d:Memory)(i:Instr),
    Execute (i_repeat 0 i) d d
| xRepeatS: forall (d1 d2 d3:Memory)(i:Instr)(n:nat),
    Execute i d1 d2 -> Execute (i_repeat n i) d2 d3 -> Execute (i_repeat (S n) i) d1 d3
| xBeginEnd: forall (d d1:Memory)(p:LInstr),
    ExecuteL p d d1 -> Execute (i_block p) d d1
with ExecuteL: LInstr -> Memory -> Memory -> Prop :=
  xEmptyBlock: forall d:Memory,
    ExecuteL li_empty d d
| xNext: forall (d d1 d2:Memory)(i:Instr)(li:LInstr),
    Execute i d d1 -> ExecuteL li d1 d2 -> ExecuteL (li_cons i li) d d2.

(* Negating the guard swaps the branches *)
Theorem if_negated_swaps: forall (d d':Memory)(c:BoolExpr)(e1 e2:Instr),
  Execute (i_if (be_not c) e1 e2) d d' -> Execute (i_if c e2 e1) d d'.
Proof.
intros d d' c e1 e2 H;
inversion H; inversion H5; [apply xIFelse | apply xIFthen]; auto.
Qed.

(* A false guard leaves memory unchanged *)
Theorem while_false_noop: forall (d d':Memory)(p:Instr),
  Execute (i_while (be_bool false) p) d d' -> d = d'.
Proof.
intros d d' p H; inversion H; auto; inversion H2.
Qed.

(* Unfolding a while loop once *)
Theorem while_unfold: forall (d d':Memory)(c:BoolExpr)(p:Instr),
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
Theorem repeat_unfold: forall (d1 d2:Memory)(n:nat)(i:Instr),
  ExecuteL (i ; i_repeat n i ; li_empty) d1 d2 -> Execute (i_repeat (S n) i) d1 d2.
Proof.
intros d1 d2 n i H;
inversion_clear H;
inversion_clear H1;
inversion_clear H2 in H;
apply (xRepeatS d1 d0 d2); auto.
Qed.

(* Repeat counts add *)
Theorem repeat_add: forall (n1 n2:nat)(d1 d2 d3:Memory)(i:Instr),
  Execute (i_repeat n1 i) d1 d2 -> Execute (i_repeat n2 i) d2 d3 -> Execute (i_repeat (add n1 n2) i) d1 d3.
Proof.
induction n1; intros n2 d1 d2 d3 i H I.
inversion_clear H; auto.
inversion_clear H; simpl;
apply (xRepeatS d1 d4 d3); auto;
apply (IHn1 n2 d4 d2 d3); auto.
Qed.

(* The sample program sets v1 true and v2 false *)
Theorem pp_sets_v1_v2: forall (d d1:Memory)(v1 v2:Var),
  v1 <> v2 -> Execute (PP v1 v2) d d1 -> BEval (be_var v1) d1 true /\ BEval (be_var v2) d1 false.
Proof.
intros d d1 v1 v2 IEQ H; inversion_clear H; inversion_clear H0; inversion_clear H1; inversion_clear H2 in H0.
split; inversion_clear H0; inversion_clear H in H1; inversion_clear H0 in H1.
cut (lookup (update (update d v1 true) v2 w) v1 = true).
intro; rewrite <- H at 2; apply evar.
cut (lookup (update d v1 true) v1 = true).
intro; rewrite <- H at 2; apply (lookup_update_other (update d v1 true) v2 v1 w); auto.
apply lookup_update_same.
(* split *)
cut (lookup (update (update d v1 true) v2 w) v2 = false).
intro; rewrite <- H; apply evar.
cut (w = false).
intro; rewrite <- H; apply lookup_update_same.
inversion H1; auto; inversion H0; symmetry; apply lookup_update_same.
Qed.

End OperationalSemantics.