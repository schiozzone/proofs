From proofs.propositional_calculus Require Import constructive.

Require Import Classical.
Check classic.

Section Translation.

(* Database normalisation and redundancy *)
(* Atoms *)
Variable NM RED CONS UTIL : Prop.

Hypothesis H1 : ~NM \/ ~RED.
Hypothesis H2 : CONS \/ ~UTIL.

Theorem database_consistent : (NM /\ UTIL) -> (CONS /\ ~RED).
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
Theorem imp_const_auto: A->B->A.
Proof.
tauto.
Qed.

Theorem or_swap_auto: A\/B <-> B\/A.
Proof.
tauto.
Qed.
(* The Scottish club: an inconsistent rule set *)
Variable E:Prop. (* is a Scot *)
Variable R:Prop. (* wears red socks *)
Variable K:Prop. (* wears a kilt *)
Variable C:Prop. (* is married *)
Variable D:Prop. (* goes out on Sundays *)

Hypothesis R1: ~E -> R.
Hypothesis R2: K \/ ~R.
Hypothesis R3: C -> ~D.
Hypothesis R4: D <-> E.
Hypothesis R5: K -> (E /\ C).
Hypothesis R6: E -> K.

Theorem scottish_club_absurd: False.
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

Theorem scottish_club_absurd_auto: False.
Proof.
tauto.
Qed.

(* Differential diagnosis *)
(* Atoms *)
Variable PF:Prop. (* the patient has a fever *)
Variable PA:Prop. (* the patient has yellowish skin *)
Variable PH:Prop. (* the patient has hepatitis *)
Variable PR:Prop. (* the patient has rubella *)

Hypothesis Rule1: (PF \/ PA) -> (PH \/ PR).
Hypothesis Rule2: ~PR \/ PF.
Hypothesis Rule3: (PH /\ ~PR) -> PA.

Theorem diagnosis_rubella: (~PA /\ PF) -> PR.
Proof.
intro P. elim P. intros Q S.
apply contraposition in Rule3. (* contraposition *)
elim Rule1.
intro T. 
unfold not in Rule3.

elim (classic PR).
intro. assumption.
intro U.
cut (PH /\ ~PR). intro V.
elim (Rule3 V).
split; assumption.
intro. assumption.
left. assumption.
assumption.
Qed.
End Translation.

Section ZooPuzzle.

Variables Q N H V TL : Prop.

(*
   Q  ---> is a quadruped
   N  ---> swims
   H  ---> is herbivorous
   V  ---> flies
   TL ---> drinks milk
*)

Hypothesis R1 : Q -> ~N.
Hypothesis R2 : H -> V.
Hypothesis R3 : H \/ TL.
Hypothesis R4 : V \/ ~TL.
Hypothesis R5 : V -> H /\ Q.
Hypothesis R6 : N <-> H.

Lemma zoo_rules_absurd : False.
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
