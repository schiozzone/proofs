(* Parcial *)

Section Problema1.

Require Import Classical.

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

End Problema1.


Section Problema2.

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

End Problema2.


Section Problema3.

Variable C : Set.
Variables T U : C -> C -> Prop.

Lemma L3: (exists x1:C, forall x2:C, U x1 x2 -> ~T x1 x2) ->
forall x3:C, exists x4:C, T x4 x3 -> ~U x4 x3.
Proof.
intros H x.
elim H.
intros y I.
exists y.
cut (U y x -> ~ T y x); try apply I.
intros J K L.
absurd (T y x); try apply J; assumption.
Qed.

End Problema3.


Section Problema4.

Variable Bool: Set.
Variable TRUE : Bool.
Variable FALSE : Bool.
Variable Not : Bool -> Bool.
Variable Imp : Bool -> Bool -> Bool.
Variable Xor : Bool -> Bool -> Bool.
Axiom Disc : ~ (FALSE = TRUE).
Axiom BoolVal : forall b : Bool, b = TRUE \/ b = FALSE.
Axiom NotTrue : Not TRUE = FALSE.
Axiom NotFalse : Not FALSE = TRUE.
Axiom ImpFalse : forall b : Bool, Imp FALSE b = TRUE.
Axiom ImpTrue : forall b : Bool, Imp TRUE b = b.
Axiom XorTrue : forall b : Bool, Xor TRUE b = Not b.
Axiom XorFalse : forall b : Bool, Xor FALSE b = b.

Lemma L41 : forall b: Bool, Xor b b = FALSE.
Proof.
intro b.
elim (BoolVal b); intro H;
rewrite -> H.
rewrite <- NotTrue.
exact (XorTrue TRUE).
exact (XorFalse FALSE).
Qed.

Lemma L42: forall b1 b2: Bool, Imp b1 b2 = FALSE -> b1 = TRUE /\ b2 = FALSE.
Proof.
intros x y H.
split.
(* x = TRUE *)
elim (BoolVal x); intro I; try assumption.
rewrite -> I.
rewrite <- H.
rewrite -> I.
exact (ImpFalse y).
(* y = FALSE *)
elim (BoolVal y); intro I; try assumption.
elim (BoolVal x); intro J.
rewrite <- H.
rewrite -> J.
symmetry.
exact (ImpTrue y).
rewrite -> I.
rewrite <- H.
rewrite -> J.
symmetry.
exact (ImpFalse y).
Qed.

Lemma L43: forall b1 b2: Bool, Xor b1 b2 = TRUE -> Imp b1 (Not b2) = TRUE.
Proof.
intros x y H.
cut (x = Not y); try intro J.
rewrite <- J.
elim (BoolVal x); intro K;
rewrite -> K.
exact (ImpTrue TRUE).
exact (ImpFalse FALSE).
(* x = Not y *)
elim (BoolVal x); intro K.
rewrite -> K.
rewrite <- H.
rewrite -> K.
exact (XorTrue y).
cut (y = TRUE); try intro J.
rewrite -> J.
rewrite -> NotTrue.
assumption.
rewrite <- H.
rewrite -> K.
symmetry.
exact (XorFalse y).
Qed.


End Problema4.


Section Problema5.

Parameter ABnat : forall n : nat, Set.
Parameter null : ABnat 0.
Parameter add : forall n m : nat, ABnat n -> ABnat m -> nat -> ABnat (n+m+1).

Definition AB_1 := add 0 0 null null 7.
Definition AB_2 := add 1 0 AB_1 null 6.
Definition AB_3 := add 0 2 null AB_2 5.
Check AB_3.
(*
  5
   \
    6
   /
  7
*)

Parameter ABGen : forall X:Set, forall n:nat, Set.
Parameter nullGen : forall X:Set, ABGen X 0.
Parameter addGen : forall X:Set, forall n m:nat, ABGen X n -> ABGen X m -> X -> ABGen X (n+m+1).

(* Mismo arbol que la parte anterior para verificar *)
Definition test :=
  addGen nat 0 2 (nullGen nat) (
    addGen nat 1 0 (
      addGen nat 0 0 (nullGen nat) (nullGen nat) 7 
    ) (nullGen nat) 6
  ) 5 : ABGen nat 3.
Check test.

End Problema5.

