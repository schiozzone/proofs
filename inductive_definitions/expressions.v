From CFPTT.inductive_definitions Require Import booleans_and_arithmetic.

Section ArithmeticExpressions.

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

End ArithmeticExpressions.
