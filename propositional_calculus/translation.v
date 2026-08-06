From CFPTT.propositional_calculus Require Import constructive.

Require Import Classical.
Check classic.

Section Translation.

(* Database normalisation and redundancy *)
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

(* The same results discharged automatically *)
Variables A B:Prop.
Theorem e101: A->B->A.
Proof.
tauto.
Qed.

Theorem e102: A\/B <-> B\/A.
Proof.
tauto.
Qed.
(* The Scottish club: an inconsistent rule set *)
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

(* Differential diagnosis *)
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
End Translation.

Section ZooPuzzle.

Variables Q N H V TL : Prop.

(*
   Q  ---> Es cuadrupedo
   N  ---> Nada
   H  ---> Es herbivoro
   V  ---> Vuela
   TL ---> Toma Leche
*)

Hypothesis R1 : Q -> ~N.
Hypothesis R2 : H -> V.
Hypothesis R3 : H \/ TL.
Hypothesis R4 : V \/ ~TL.
Hypothesis R5 : V -> H /\ Q.
Hypothesis R6 : N <-> H.

Lemma L2 : False.
Proof.
elim R4; intro I.
(* V *)
elim (R5 I). intros J K.
cut N.
apply R1. assumption.
apply R6. assumption.
(* ~TL *)
elim R3; intro J.
cut N.
apply R1. apply R5. apply R2. assumption.
apply R6. assumption.
absurd TL; assumption.
Qed.

End ZooPuzzle.
