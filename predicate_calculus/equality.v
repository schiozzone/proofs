Section PeanoArithmetic.

Variable nat : Set.
Variable  O  : nat.
Variable  S  : nat -> nat.

Axiom disc   : forall n:nat, ~O=(S n).
Axiom inj    : forall n m:nat, (S n)=(S m) -> n=m.
Axiom allNat : forall n:nat, n = O \/ exists m: nat, S m = n.

Variable sum prod : nat->nat->nat.

Axiom sum0   : forall n :nat, (sum n O)=n.
Axiom sumS   : forall n m :nat, (sum n (S m))=(S (sum n m)).
Axiom prod0  : forall n :nat, (prod n O)=O.
Axiom prodS  : forall n m :nat, (prod n (S m))=(sum n (prod n m)).

Lemma L10_1: (sum (S O) (S O)) = (S (S O)).
Proof.
rewrite -> sumS.
rewrite -> sum0.
reflexivity.
Qed.

Lemma L10_2: forall n :nat, ~(O=n /\ (exists m :nat, n = (S m))).
Proof.
intro n.
intro H.
elim H.
intro I.
rewrite <- I.
intro J. elim J.
exact disc.
Qed.

Lemma prod_neutro: forall n :nat, (prod n (S O)) = n.
Proof.
intro n.
rewrite -> prodS.
rewrite -> prod0.
rewrite -> sum0.
reflexivity.
Qed.

Lemma diff: forall n:nat, ~(S (S n))=(S O).
Proof.
intros n H.
elim (disc n).
symmetry.
apply inj.
apply H.
Qed.

Lemma L10_3: forall n: nat, exists m: nat, prod n (S m) = sum n n. 
Proof.
intro n.
exists (S O).
do 2 rewrite -> prodS.
rewrite -> prod0.
rewrite -> sum0.
reflexivity.
Qed.

Lemma L10_4: forall m n: nat, n <> O -> sum m n <> O.  
Proof.
intros m n.
intro H.
elim (allNat n).
intro I.
absurd (n = O); assumption.
intro J.
elim J.
intro x.
intro K.
rewrite <- K.
rewrite -> sumS.
(* GOAL: S (sum m x) ≠ O *)
intro L.
symmetry in L.
elim (disc (sum m x)).
apply L.
Qed.

Lemma L10_5: forall m n: nat, sum m n = O -> m = O /\ n = O.  
Proof.
intros m n H.
split.
(* m = 0 *)
symmetry.
rewrite <- H.
elim (allNat n); intro I.
(* (allNat n) goal 1 *)
rewrite -> I.
rewrite -> sum0.
reflexivity.
(* (allNat n) goal 2 *)
absurd (sum m n = O).
(* ~(sum m n = O) *)
elim I. intros x J.
apply L10_4.
rewrite <- J.
intro K.
apply (disc x).
rewrite -> K. reflexivity.
(* (sum m n = O) *)
apply H.
(* n = 0 *)
elim (allNat n); intro I.
apply I.
absurd (sum m n = O).
(* ~(sum m n = O) *)
elim I. intros x J.
apply L10_4.
rewrite <- J.
intro K.
apply (disc x).
rewrite -> K. reflexivity.
(* (sum m n = O) *)
apply H.
Qed.


Lemma L10_6: forall m n: nat, prod m n = O -> m = O \/ n = O.  
Proof.
intros m n H.
elim (allNat n); intro I.
right. apply I.

left. elim I. intros x J.
elim (L10_5 m (prod m x)).
intros K L. apply K.
rewrite <- prodS.
rewrite -> J.
apply H.
Qed.

End PeanoArithmetic.



Section OrderInversion.


Variable le : nat->nat->Prop.
Axiom leinv: forall n m:nat, (le n m) -> n=O \/
      (exists p:nat, (exists q:nat, n=(S p)/\ m=(S q) /\ (le p q))).

Lemma notle_s_o: forall n:nat, ~(le (S n) O).
Proof.
intros n H.
elim (leinv (S n) O).
intro I.
cut (O = S n).
exact (disc nat O S n). (* Tengo que volver a especificar nat, O y S por estar fuera de la seccion *)
symmetry. apply I.
intro I. elim I. intro x.
intro J. elim J. intro y.
intro K. elim K. intros K1 K2. elim K2. intros K3 K4.
apply (disc nat O S y).
apply K3.
apply H.
Qed.

End OrderInversion.
(* ---------------------------------------------------------------------------
   A two-element boolean algebra over an abstract carrier, given by eight
   axioms. The axiom names do not collide with those of the Peano section above
   only because `Disc` and `disc` differ in case, and Rocq is case-sensitive.
   --------------------------------------------------------------------------- *)

Section BooleanAlgebra.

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

End BooleanAlgebra.
