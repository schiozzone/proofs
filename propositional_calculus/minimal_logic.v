Section MinimalLogic.
Variables A B C : Prop.

(* Identity: the I combinator *)
Theorem e11: A->A.
Proof.
intro.
assumption.
Qed.

(* Constant: the K combinator *)
Theorem e12: A->B->A.
Proof.
intros.
assumption.
Qed.

(* Distribution: the S combinator *)
Theorem e13: (A->(B->C))->(A->B)->(A->C).
Proof.
intros P Q R.
apply P.
assumption.
apply Q.
assumption.
Qed.

(* Transitivity of implication *)
Theorem e21: (A->B)->(B->C)->A->C.
Proof.
intros P Q R.
apply Q.
apply P.
assumption.
Qed.

(* Exchange of antecedents *)
Theorem e22: (A->B->C)->B->A->C.
Proof.
intros P Q R.
apply P.
assumption.
assumption.
Qed.

(* Two distinct proofs of A -> A -> A *)
Theorem e31_1: A->A->A.
Proof.
intros.
assumption.
Qed.

Theorem e31_2: A->A->A.
Proof.
intro P.
exact e11.
Qed.

(* Two distinct proofs, the second reusing the identity lemma *)
Theorem e32_1: (A->B->C)->A->(A->C)->B->C.
Proof.
intros P Q R S.
apply R.
assumption.
Qed.

Theorem e32_2: (A->B->C)->A->(A->C)->B->C.
Proof.
intros P Q R.
apply P.
assumption.
Qed.
End MinimalLogic.
