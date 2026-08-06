Require Import Classical.
Check classic.

Section ClassicalLogic.
Variables A B C : Prop.

(* Double negation elimination, from excluded middle *)
Theorem e71: A \/ ~A -> ~~A->A.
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
Theorem e72: A\/~A -> ((A->B) \/ (B->A)).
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
Theorem e73: (A \/ ~A) -> ~(A /\ B) -> ~A \/ ~B.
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
(* Double negation elimination, via the classic axiom *)
Theorem e81: forall A:Prop, ~~A->A.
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
Theorem e82: forall A B:Prop, (A->B)\/(B ->A).
Proof.
intros D E.
elim (classic D).
intro P. right. intro. assumption.
intro P. left. intro Q. absurd D. assumption. assumption.
Qed.

(* De Morgan for conjunction, via the classic axiom *)
Theorem e83: forall A B:Prop, ~(A/\B)-> ~A \/ ~B.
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

Lemma L1 :  (P -> R) \/ (R -> P).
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
