(* Practico 5 *)

Require Import Coq.Init.Nat.
Require Import Setoid.

Section Ejercicio1.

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

End Ejercicio1.


Section Ejercicio2.

(* Sin hacer *)
(* Requiere las definiciones del práctico 4 *)

End Ejercicio2.


Section Ejercicio3.

(* Sin hacer *)

End Ejercicio3.


Section Ejercicio4.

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

End Ejercicio4.


Section Ejercicio5.

(* Parte 1*)
Definition Var:= nat.

Inductive BoolExpr: Set :=
  be_var: Var -> BoolExpr
| be_bool: bool -> BoolExpr
| be_and: BoolExpr -> BoolExpr -> BoolExpr
| be_not: BoolExpr -> BoolExpr.

(* Parte 2 *)
Definition Valor:= bool.
Definition Memoria:= (Var -> bool).

Definition lookup: Memoria -> Var -> Valor :=
  fun d:Memoria => fun v:Var => (d v).

Inductive BEval: BoolExpr -> Memoria -> Valor -> Prop:=
  evar: forall v:Var, forall d:Memoria, BEval (be_var v) d (lookup d v)
| eboolt: forall d:Memoria, BEval (be_bool true) d true
| eboolf: forall d:Memoria, BEval (be_bool false) d false
| eandl: forall e1 e2:BoolExpr, forall d:Memoria, BEval e1 d false -> BEval (be_and e1 e2) d false
| eandr: forall e1 e2:BoolExpr, forall d:Memoria, BEval e2 d false -> BEval (be_and e1 e2) d false
| eandlr: forall e1 e2:BoolExpr, forall d:Memoria, BEval e1 d true -> BEval e2 d true -> BEval (be_and e1 e2) d true
| enott: forall e:BoolExpr, forall d:Memoria, BEval e d true -> BEval (be_not e) d false
| enotf: forall e:BoolExpr, forall d:Memoria, BEval e d false -> BEval (be_not e) d true.

(* Parte 3 *)
Lemma l3a: forall d:Memoria, ~(BEval (be_bool true) d false).
Proof.
intros d H.
inversion H.
Qed.

Lemma l3b: forall d:Memoria, forall e1 e2:BoolExpr, forall w:Valor,
  BEval e1 d true -> BEval e2 d w -> BEval (be_and e1 e2) d w.
Proof.
intros d e1 e2 w H I.
case_eq w; intro J; rewrite J in I.
apply eandlr; assumption.
apply eandr; assumption.
Qed.

Lemma l3c: forall d:Memoria, forall e:BoolExpr, forall w1 w2:Valor,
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

(*
  La letra del ejercicio pide probar que
  "Si (BEval e1 d false) entonces no se da que (BEval (be_not (be_and e1 e2)) d true)"
  pero esto es imposible de probar ya que es falso!
  Supongo que es un error en la letra, así que acá dejo la prueba de que "sí se da".
*)
Lemma l3d: forall d:Memoria, forall e1 e2:BoolExpr, BEval e1 d false -> BEval (be_not (be_and e1 e2)) d true.
Proof.
intros d e1 e2 H.
apply enotf.
apply eandl.
auto.
Qed.

(* Parte 4 *)
Fixpoint beval (d:Memoria)(e:BoolExpr): Valor:=
match e with
  be_var v => lookup d v
| be_bool b => b
| be_and l r => match (beval d l) with
    false => false
  | true => beval d r
  end
| be_not e => negb (beval d e)
end.

(* Parte 5 *)
Theorem eval_correcta: forall d:Memoria, forall e:BoolExpr, BEval e d (beval d e).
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

End Ejercicio5.


Section Ejercicio6.

(* Parte 1 *)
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

(* Parte 2 *)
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

(* Parte 3 *)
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

(* Parte 4 *)
Theorem e64: forall d:Memoria, forall v:Var, forall w:Valor, lookup (update d v w) v = w.
Proof.
intros d v w.
compute.
rewrite eq_nat_reflx.
auto.
Qed.

(* Parte 5 *)
Theorem e65: forall d:Memoria, forall v v':Var, forall w:Valor, v <> v' -> lookup (update d v w) v' = lookup d v'.
Proof.
intros d v v' w IEQ.
compute.
induction eqb eqn:EQ; auto.
absurd (v=v'); auto.
apply eq_nat_prop; auto.
Qed.

End Ejercicio6.


Section Ejercicio7.
(* Traigo de la sección anterior: *)
Notation "i ; li" := (li_cons i li) (at level 100, right associativity).

(* Parte 1 *)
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

(* Parte 2 *)
Theorem e72: forall (d d':Memoria)(c:BoolExpr)(e1 e2:Instr),
  Execute (i_if (be_not c) e1 e2) d d' -> Execute (i_if c e2 e1) d d'.
Proof.
intros d d' c e1 e2 H;
inversion H; inversion H5; [apply xIFelse | apply xIFthen]; auto.
Qed.

(* Parte 3 *)
Theorem e73: forall (d d':Memoria)(p:Instr),
  Execute (i_while (be_bool false) p) d d' -> d = d'.
Proof.
intros d d' p H; inversion H; auto; inversion H2.
Qed.

(* Parte 4 *)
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

(* Parte 5 *)
Theorem e75: forall (d1 d2:Memoria)(n:nat)(i:Instr),
  ExecuteL (i ; i_repeat n i ; li_empty) d1 d2 -> Execute (i_repeat (S n) i) d1 d2.
Proof.
intros d1 d2 n i H;
inversion_clear H;
inversion_clear H1;
inversion_clear H2 in H;
apply (xRepeatS d1 d0 d2); auto.
Qed.

(* Parte 6 *)
Theorem e76: forall (n1 n2:nat)(d1 d2 d3:Memoria)(i:Instr),
  Execute (i_repeat n1 i) d1 d2 -> Execute (i_repeat n2 i) d2 d3 -> Execute (i_repeat (add n1 n2) i) d1 d3.
Proof.
induction n1; intros n2 d1 d2 d3 i H I.
inversion_clear H; auto.
inversion_clear H; simpl;
apply (xRepeatS d1 d4 d3); auto;
apply (IHn1 n2 d4 d2 d3); auto.
Qed.

(* Parte 7 *)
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

End Ejercicio7.