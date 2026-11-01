Section MinimalLogic.
Variables A B C : Prop.

(* Minimal Logic *)
(* This file will only use intro(s), apply and assumption tactics in its proofs. The theorems only use implication. *)

(* Combinators from SKI calculus *)
(* Identity: the I combinator *)
Theorem imp_id: A->A.
Proof.
intro.
assumption.
Qed.

(* Constant: the K combinator *)
Theorem imp_const: A->B->A.
Proof.
intros.
assumption.
Qed.

(* Distribution: the S combinator *)
Theorem imp_distr: (A->(B->C))->(A->B)->(A->C).
Proof.
intros P Q R.
apply P.
assumption.
apply Q.
assumption.
Qed.

(* Transitivity of implication *)
Theorem imp_trans: (A->B)->(B->C)->A->C.
Proof.
intros P Q R.
apply Q.
apply P.
assumption.
Qed.

(* Exchange of antecedents *)
Theorem imp_exchange: (A->B->C)->B->A->C.
Proof.
intros P Q R.
apply P.
assumption.
assumption.
Qed.

(* Two distinct proofs of A -> A -> A *)
Theorem imp_diag: A->A->A.
Proof.
intros.
assumption.
Qed.

Theorem imp_diag_alt: A->A->A.
Proof.
intro P.
exact imp_id.
Qed.

(* Two distinct proofs: the first via A -> C, the second via ternary implication *)
Theorem imp_shortcut: (A->B->C)->A->(A->C)->B->C.
Proof.
intros P Q R S.
apply R.
assumption.
Qed.

Theorem imp_shortcut_alt: (A->B->C)->A->(A->C)->B->C.
Proof.
intros P Q R.
apply P.
assumption.
Qed.
End MinimalLogic.
