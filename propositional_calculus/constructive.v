Section ConstructiveLogic.
Variables A B C : Prop.

(* Double negation introduction *)
Theorem nn_intro: A -> ~~A.
Proof.
unfold not.
intros P Q.
apply Q.
assumption.
Qed.

(* Conjunction introduction *)
Theorem and_intro: A -> B -> (A /\ B).
Proof.
intros P Q.
split.
assumption.
assumption.
Qed.

(* Uncurrying *)
Theorem and_uncurry: (A->B->C) -> (A/\B->C).
Proof.
intros P R.
elim R.
assumption.
Qed.

(* Left disjunction introduction *)
Theorem or_intro_left: A->(A\/B).
Proof.
intro P.
left.
assumption.
Qed.

(* Right disjunction introduction *)
Theorem or_intro_right: B->(A\/B).
Proof.
intro P.
right.
assumption.
Qed.

(* Commutativity of disjunction *)
Theorem or_swap: (A \/ B) -> (B \/ A).
Proof.
intro P.
elim P.
intro.
right.
assumption.
intro.
left.
assumption.
Qed.

(* Disjunction elimination *)
Theorem or_case: (A->C)->(B->C)->A\/B->C.
Proof.
intros P Q R.
elim R.
exact P.
exact Q.
Qed.

(* Ex falso quodlibet *)
Theorem false_any: False->A.
Proof.
intro P.
elim P.
Qed.

(* Contraposition -- reused by the translation module *)
Theorem contraposition: (A->B)-> ~B-> ~A.
Proof.
unfold not.
intros P Q R.
apply Q.
apply P.
assumption.
Qed.

(* Non-contradiction *)
Theorem non_contradiction: ~(A/\~A).
Proof.
unfold not.
intro P.
elim P.
intros Q R.
apply R.
assumption.
Qed.

(* Contraposition in conjunctive form *)
Theorem contraposition_and: (A->B)-> ~(A/\~B).
Proof.
unfold not.
intros P Q.
elim Q.
intros R S.
apply S.
apply P.
assumption.
Qed.

(* A conjunction refutes the negated implication *)
Theorem and_not_imp_not: (A/\B)->~(A->~B).
Proof.
unfold not.
intros P Q.
apply Q.
elim P.
intros R S.
assumption.
elim P.
intros R S.
assumption.
Qed.

(* A negation and its double negation are jointly absurd *)
Theorem neg_and_nn_absurd: (~A /\ ~~A) -> False.
Proof.
intro P.
absurd (not A).
elim P.
intros R S.
exact S.
elim P.
intros R S.
exact R.
Qed.

(* Disjunction entails the negation of both negations *)
Theorem or_not_and_not: (A\/B) -> ~(~A/\~B).
Proof.
intros P Q.
elim P.
elim Q.
intros R S.
exact R.
elim Q.
intros R S.
exact S.
Qed.

(* Commutativity of disjunction, as an equivalence *)
Theorem or_swap_iff: A\/B <-> B\/A.
Proof.
unfold iff.
split.
intro P.
elim P.
intro Q.
right.
assumption.
intro Q.
left.
assumption.
intro P.
elim P.
intro Q.
right.
assumption.
intro Q.
left.
assumption.
Qed.

(* Disjunction plus an implication yields the right disjunct *)
Theorem or_imp_right: A\/B -> ((A->B)->B).
Proof.
intros P.
elim P.
intros Q R.
apply R.
assumption.
intros Q R.
assumption.
Qed.
End ConstructiveLogic.
