(* Practico 1 *)

Section P1.
Variables A B C:Prop.

(* Ej 1.1 *)
Theorem e11: A->A.
Proof.
intro.
assumption.
Qed.

(* Ej 1.2 *)
Theorem e12: A->B->A.
Proof.
intros.
assumption.
Qed.

(* Ej 1.3 *)
Theorem e13: (A->(B->C))->(A->B)->(A->C).
Proof.
intros P Q R.
apply P.
assumption.
apply Q.
assumption.
Qed.

(*Ej 2.1 *)
Theorem e21: (A->B)->(B->C)->A->C.
Proof.
intros P Q R.
apply Q.
apply P.
assumption.
Qed.

(*Ej 2.2 *)
Theorem e22: (A->B->C)->B->A->C.
Proof.
intros P Q R.
apply P.
assumption.
assumption.
Qed.

(*Ej 3.1 *)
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

(* Ej 3.2 *)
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

(* Ej 4.1 *)
Theorem e41: A -> ~~A.
Proof.
unfold not.
intros P Q.
apply Q.
assumption.
Qed.

(* Ej 4.2 *)
Theorem e42: A -> B -> (A /\ B).
Proof.
intros P Q.
split.
assumption.
assumption.
Qed.

(* Ej 4.3 *)
Theorem e43: (A->B->C) -> (A/\B->C).
Proof.
intros P R.
elim R.
assumption.
Qed.

(* Ej 4.4 *)
Theorem e44: A->(A\/B).
Proof.
intro P.
left.
assumption.
Qed.

(* Ej 4.5 *)
Theorem e45: B->(A\/B).
Proof.
intro P.
right.
assumption.
Qed.

(* Ej 4.6 *)
Theorem e46: (A \/ B) -> (B \/ A).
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

(* Ej 4.7 *)
Theorem e47: (A->C)->(B->C)->A\/B->C.
Proof.
intros P Q R.
elim R.
exact P.
exact Q.
Qed.

(* Ej 4.8 *)
Theorem e48: False->A.
Proof.
intro P.
elim P.
Qed.

(* Ej 5.1 *)
Theorem e51: (A->B)-> ~B-> ~A.
Proof.
unfold not.
intros P Q R.
apply Q.
apply P.
assumption.
Qed.

(* Ej 5.2 *)
Theorem e52: ~(A/\~A).
Proof.
unfold not.
intro P.
elim P.
intros Q R.
apply R.
assumption.
Qed.

(* Ej 5.3 *)
Theorem e53: (A->B)-> ~(A/\~B).
Proof.
unfold not.
intros P Q.
elim Q.
intros R S.
apply S.
apply P.
assumption.
Qed.

(* Ej 5.4 *)
Theorem e54: (A/\B)->~(A->~B).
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

(* Ej 5.5 *)
Theorem e55: (~A /\ ~~A) -> False.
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

(* Ej 6.1 *)
Theorem e61: (A\/B) -> ~(~A/\~B).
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

(* Ej 6.2 *)
Theorem e62: A\/B <-> B\/A.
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

(* Ej 6.3 *)
Theorem e63: A\/B -> ((A->B)->B).
Proof.
intros P.
elim P.
intros Q R.
apply R.
assumption.
intros Q R.
assumption.
Qed.

End P1.


Section Logica_Clasica.
Variables A B C: Prop.

(* Ej 7.1 *)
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

(* Ej 7.2 *)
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

(* Ej 7.3 *)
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


Require Import Classical.
Check classic.

(* Ej 8.1 *)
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

(* Ej 8.2 *)
Theorem e82: forall A B:Prop, (A->B)\/(B ->A).
Proof.
intros D E.
elim (classic D).
intro P. right. intro. assumption.
intro P. left. intro Q. absurd D. assumption. assumption.
Qed.

(* Ej 8.3 *)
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

End Logica_Clasica.


Section Traducciones.

(* Ej 9 *)
(* Definiciones *)
Variable NM RED CONS UTIL : Prop.

Hypothesis H1 : ~NM \/ ~RED.
Hypothesis H2 : CONS \/ ~UTIL.

Theorem ej9 : (NM /\ UTIL) -> (CONS /\ ~RED).
Proof.
intro P.
split.
elim H2.
intro. assumption.
elim P. intros Q R S.
absurd UTIL. assumption. assumption.
elim H1.
elim P. intros Q R S.
absurd NM. assumption. assumption.
intro. assumption.
Qed.

(* Ej 10 *)
Variables A B:Prop.
Theorem e101: A->B->A.
Proof.
tauto.
Qed.

Theorem e102: A\/B <-> B\/A.
Proof.
tauto.
Qed.

Require Import Classical.
Check classic.

(* Ej 11 *)
Variable E:Prop. (* Es escocés *)
Variable R:Prop. (* Medias rojas *)
Variable K:Prop. (* Usa kilt *)
Variable C:Prop. (* Está casado *)
Variable D:Prop. (* Sale los domingos *)

Hypothesis R1: ~E -> R.
Hypothesis R2: K \/ ~R.
Hypothesis R3: C -> ~D.
Hypothesis R4: D <-> E.
Hypothesis R5: K -> (E /\ C).
Hypothesis R6: E -> K.

Theorem e111: False.
Proof.
elim R2.
(* K *)
intro H.
elim (R5 H). intros I J.
absurd D.
apply R3. assumption.
apply R4. assumption.
(* ~R *)
intro H.
apply H.
apply R1.
intro I.
cut C.
intro J.
absurd D.
apply R3. assumption.
apply R4. assumption.
elim R5. intros. assumption.
apply R6. assumption.
Qed.

Theorem e112: False.
Proof.
tauto.
Qed.

(* Ej 12 *)
(* Definiciones *)
Variable PF:Prop. (* el paciente tiene fiebre *)
Variable PA:Prop. (* el paciente tiene piel amarillenta *)
Variable PH:Prop. (* el paciente tiene hepatitis *)
Variable PR:Prop. (* el paciente tiene rubeola *)

Hypothesis Regla1: (PF \/ PA) -> (PH \/ PR).
Hypothesis Regla2: ~PR \/ PF.
Hypothesis Regla3: (PH /\ ~PR) -> PA.

Theorem ej12: (~PA /\ PF) -> PR.
Proof.
intro P. elim P. intros Q S.
apply e51 in Regla3. (* Contrarreciproco *)
elim Regla1.
intro T. 
unfold not in Regla3.

elim (classic PR).
intro. assumption.
intro U.
cut (PH /\ ~PR). intro V.
elim (Regla3 V).
split; assumption.
intro. assumption.
left. assumption.
assumption.
Qed.

End Traducciones.
