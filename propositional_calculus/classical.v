Require Import Classical.
Check classic.

Section ClassicalLogic.
Variables A B C : Prop.

(* Classical Propositional Calculus *)
(* To be able to work with Classical Logic we need to add some axiom like A \/ ~A. First we will write it as an antecedent for each theorem, then we'll prove the same theorem using classic the standard library. The proofs here will use the cut and exact tactics. *)

(* Double negation elimination, from excluded middle *)
Theorem nn_elim_from_em: A \/ ~A -> ~~A->A.
Proof.
intro P.
elim P.
intros Q R.
assumption.
intros Q R.
cut False.
intro S.
elim S.
apply R.
exact Q.
Qed.

(* Totality of implication, from excluded middle *)
Theorem imp_total_from_em: A\/~A -> ((A->B) \/ (B->A)).
Proof.
intro P.
elim P.
intro Q.
right.
intro R.
assumption.
intro Q.
left.
intro R.
absurd A.
assumption.
assumption.
Qed.

(* De Morgan for conjunction, from excluded middle *)
Theorem de_morgan_and_from_em: (A \/ ~A) -> ~(A /\ B) -> ~A \/ ~B.
Proof.
intros P Q.
elim P.
intro R.
right.
intro S.
apply Q.
split.
assumption.
assumption.
intro R.
left.
assumption.
Qed.

(* Here we prove the same theorems using classic: *)
(* forall P : Prop, P \/ ~ P *)
(* Double negation elimination, via the classic axiom *)
Theorem nn_elim: forall A:Prop, ~~A->A.
Proof.
intro D.
elim (classic D).
intros P Q.
assumption.
intros P Q.
absurd (not D).
assumption. assumption.
Qed.

(* Totality of implication, via the classic axiom *)
Theorem imp_total: forall A B:Prop, (A->B)\/(B ->A).
Proof.
intros D E.
elim (classic D).
intro P. right. intro. assumption.
intro P. left. intro Q. absurd D. assumption. assumption.
Qed.

(* De Morgan for conjunction, via the classic axiom *)
Theorem de_morgan_and: forall A B:Prop, ~(A/\B)-> ~A \/ ~B.
Proof.
intros D E.
elim (classic D).
intro P.
elim (classic E).
intros Q R. unfold not in R. left. intro S. apply R. split. assumption. assumption.
intros Q R. right. assumption.
intro P.
elim (classic E).
intros Q R. left. assumption.
intros Q R. left. assumption.
Qed.
End ClassicalLogic.

Section ExcludedMiddleDisjunction.
Variables P R : Prop.

(* Same as imp_total, stated for two arbitrary variables. *)
Lemma em_disjunction :  (P -> R) \/ (R -> P).
Proof.
elim (classic P);
intro H.
right.
intro I.
assumption.
left.
intro I.
absurd P; assumption.
Qed.

End ExcludedMiddleDisjunction.
