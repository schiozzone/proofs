Section BooleanExpressionSemantics.

(* Syntax: variables and boolean expressions *)
Definition Var:= nat.

Inductive BoolExpr: Set :=
  be_var: Var -> BoolExpr
| be_bool: bool -> BoolExpr
| be_and: BoolExpr -> BoolExpr -> BoolExpr
| be_not: BoolExpr -> BoolExpr.

(* Memory, and the big-step evaluation relation *)
Definition Value:= bool.
Definition Memory:= (Var -> bool).

Definition lookup: Memory -> Var -> Value :=
  fun d:Memory => fun v:Var => (d v).

Inductive BEval: BoolExpr -> Memory -> Value -> Prop:=
  evar: forall v:Var, forall d:Memory, BEval (be_var v) d (lookup d v)
| eboolt: forall d:Memory, BEval (be_bool true) d true
| eboolf: forall d:Memory, BEval (be_bool false) d false
| eandl: forall e1 e2:BoolExpr, forall d:Memory, BEval e1 d false -> BEval (be_and e1 e2) d false
| eandr: forall e1 e2:BoolExpr, forall d:Memory, BEval e2 d false -> BEval (be_and e1 e2) d false
| eandlr: forall e1 e2:BoolExpr, forall d:Memory, BEval e1 d true -> BEval e2 d true -> BEval (be_and e1 e2) d true
| enott: forall e:BoolExpr, forall d:Memory, BEval e d true -> BEval (be_not e) d false
| enotf: forall e:BoolExpr, forall d:Memory, BEval e d false -> BEval (be_not e) d true.

(* Properties of the evaluation relation *)
Lemma bool_true_neq_false: forall d:Memory, ~(BEval (be_bool true) d false).
Proof.
intros d H.
inversion H.
Qed.

Lemma beval_and_right: forall d:Memory, forall e1 e2:BoolExpr, forall w:Value,
  BEval e1 d true -> BEval e2 d w -> BEval (be_and e1 e2) d w.
Proof.
intros d e1 e2 w H I.
case_eq w; intro J; rewrite J in I.
apply eandlr; assumption.
apply eandr; assumption.
Qed.

Lemma beval_deterministic: forall d:Memory, forall e:BoolExpr, forall w1 w2:Value,
  BEval e d w1 -> BEval e d w2 -> w1 = w2.
Proof.
intros d e w1 w2; induction e; intros H I.
(* be_var *)
inversion H in I; inversion I; auto.
(* be_bool *)
inversion H in I; inversion I; auto.
(* be_and *)
inversion H in IHe1 IHe2; inversion I in IHe1 IHe2; auto.
(* be_not *)
inversion H in IHe; inversion I in IHe; auto.
Qed.

Lemma beval_not_and_true: forall d:Memory, forall e1 e2:BoolExpr, BEval e1 d false -> BEval (be_not (be_and e1 e2)) d true.
Proof.
intros d e1 e2 H.
apply enotf.
apply eandl.
auto.
Qed.

(* A total evaluator *)
Fixpoint beval (d:Memory)(e:BoolExpr): Value:=
match e with
  be_var v => lookup d v
| be_bool b => b
| be_and l r => match (beval d l) with
    false => false
  | true => beval d r
  end
| be_not e => negb (beval d e)
end.

(* The evaluator agrees with the relation *)
Theorem beval_correct: forall d:Memory, forall e:BoolExpr, BEval e d (beval d e).
Proof.
intros d e; induction e.
(* be_var *)
simpl; constructor.
(* be_bool *)
case b; simpl; constructor.
(* be_and *)
simpl. case_eq (beval d e1); intro EQ1; rewrite EQ1 in IHe1.
case_eq (beval d e2); intro EQ2; rewrite EQ2 in IHe2.
apply eandlr; auto.
apply eandr; auto.
apply eandl; auto.
(* be_not *)
simpl; case_eq (beval d e); intro EQ; simpl; rewrite EQ in IHe.
apply enott; auto.
apply enotf; auto.
Qed.

End BooleanExpressionSemantics.
