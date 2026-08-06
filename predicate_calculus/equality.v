Section PeanoArithmetic.

Variable nat : Set.
Variable  O  : nat.
Variable  S  : nat -> nat.

Axiom zero_neq_succ   : forall n:nat, ~O=(S n).
Axiom succ_inj    : forall n m:nat, (S n)=(S m) -> n=m.
Axiom nat_cases : forall n:nat, n = O \/ exists m: nat, S m = n.

Variable sum prod : nat->nat->nat.

Axiom add_0_r   : forall n :nat, (sum n O)=n.
Axiom add_succ_r   : forall n m :nat, (sum n (S m))=(S (sum n m)).
Axiom mul_0_r  : forall n :nat, (prod n O)=O.
Axiom mul_succ_r  : forall n m :nat, (prod n (S m))=(sum n (prod n m)).

Lemma one_add_one: (sum (S O) (S O)) = (S (S O)).
Proof.
rewrite -> add_succ_r.
rewrite -> add_0_r.
reflexivity.
Qed.

Lemma not_zero_and_succ: forall n :nat, ~(O=n /\ (exists m :nat, n = (S m))).
Proof.
intro n.
intro H.
elim H.
intro I.
rewrite <- I.
intro J. elim J.
exact zero_neq_succ.
Qed.

Lemma mul_1_r: forall n :nat, (prod n (S O)) = n.
Proof.
intro n.
rewrite -> mul_succ_r.
rewrite -> mul_0_r.
rewrite -> add_0_r.
reflexivity.
Qed.

Lemma succ_succ_neq_one: forall n:nat, ~(S (S n))=(S O).
Proof.
intros n H.
elim (zero_neq_succ n).
symmetry.
apply succ_inj.
apply H.
Qed.

Lemma exists_double: forall n: nat, exists m: nat, prod n (S m) = sum n n. 
Proof.
intro n.
exists (S O).
do 2 rewrite -> mul_succ_r.
rewrite -> mul_0_r.
rewrite -> add_0_r.
reflexivity.
Qed.

Lemma add_neq_0_r: forall m n: nat, n <> O -> sum m n <> O.  
Proof.
intros m n.
intro H.
elim (nat_cases n).
intro I.
absurd (n = O); assumption.
intro J.
elim J.
intro x.
intro K.
rewrite <- K.
rewrite -> add_succ_r.
(* GOAL: S (sum m x) ≠ O *)
intro L.
symmetry in L.
elim (zero_neq_succ (sum m x)).
apply L.
Qed.

Lemma add_eq_0: forall m n: nat, sum m n = O -> m = O /\ n = O.  
Proof.
intros m n H.
split.
(* m = 0 *)
symmetry.
rewrite <- H.
elim (nat_cases n); intro I.
(* (nat_cases n) goal 1 *)
rewrite -> I.
rewrite -> add_0_r.
reflexivity.
(* (nat_cases n) goal 2 *)
absurd (sum m n = O).
(* ~(sum m n = O) *)
elim I. intros x J.
apply add_neq_0_r.
rewrite <- J.
intro K.
apply (zero_neq_succ x).
rewrite -> K. reflexivity.
(* (sum m n = O) *)
apply H.
(* n = 0 *)
elim (nat_cases n); intro I.
apply I.
absurd (sum m n = O).
(* ~(sum m n = O) *)
elim I. intros x J.
apply add_neq_0_r.
rewrite <- J.
intro K.
apply (zero_neq_succ x).
rewrite -> K. reflexivity.
(* (sum m n = O) *)
apply H.
Qed.


Lemma mul_eq_0: forall m n: nat, prod m n = O -> m = O \/ n = O.  
Proof.
intros m n H.
elim (nat_cases n); intro I.
right. apply I.

left. elim I. intros x J.
elim (add_eq_0 m (prod m x)).
intros K L. apply K.
rewrite <- mul_succ_r.
rewrite -> J.
apply H.
Qed.

End PeanoArithmetic.



Section OrderInversion.


Variable le : nat->nat->Prop.
Axiom le_inv: forall n m:nat, (le n m) -> n=O \/
      (exists p:nat, (exists q:nat, n=(S p)/\ m=(S q) /\ (le p q))).

Lemma not_le_succ_0: forall n:nat, ~(le (S n) O).
Proof.
intros n H.
elim (le_inv (S n) O).
intro I.
cut (O = S n).
exact (zero_neq_succ nat O S n). (* nat, O and S must be named explicitly again: we are outside the section *)
symmetry. apply I.
intro I. elim I. intro x.
intro J. elim J. intro y.
intro K. elim K. intros K1 K2. elim K2. intros K3 K4.
apply (zero_neq_succ nat O S y).
apply K3.
apply H.
Qed.

End OrderInversion.

(* A two-element boolean algebra over an abstract carrier, given by eight axioms. *)

Section BooleanAlgebra.

Variable Bool: Set.
Variable TRUE : Bool.
Variable FALSE : Bool.
Variable Not : Bool -> Bool.
Variable Imp : Bool -> Bool -> Bool.
Variable Xor : Bool -> Bool -> Bool.
Axiom bool_false_neq_true : ~ (FALSE = TRUE).
Axiom bool_cases : forall b : Bool, b = TRUE \/ b = FALSE.
Axiom not_true : Not TRUE = FALSE.
Axiom not_false : Not FALSE = TRUE.
Axiom imp_false_l : forall b : Bool, Imp FALSE b = TRUE.
Axiom imp_true_l : forall b : Bool, Imp TRUE b = b.
Axiom xor_true_l : forall b : Bool, Xor TRUE b = Not b.
Axiom xor_false_l : forall b : Bool, Xor FALSE b = b.

Lemma xor_self : forall b: Bool, Xor b b = FALSE.
Proof.
intro b.
elim (bool_cases b); intro H;
rewrite -> H.
rewrite <- not_true.
exact (xor_true_l TRUE).
exact (xor_false_l FALSE).
Qed.

Lemma imp_eq_false: forall b1 b2: Bool, Imp b1 b2 = FALSE -> b1 = TRUE /\ b2 = FALSE.
Proof.
intros x y H.
split.
(* x = TRUE *)
elim (bool_cases x); intro I; try assumption.
rewrite -> I.
rewrite <- H.
rewrite -> I.
exact (imp_false_l y).
(* y = FALSE *)
elim (bool_cases y); intro I; try assumption.
elim (bool_cases x); intro J.
rewrite <- H.
rewrite -> J.
symmetry.
exact (imp_true_l y).
rewrite -> I.
rewrite <- H.
rewrite -> J.
symmetry.
exact (imp_false_l y).
Qed.

Lemma xor_true_imp_not: forall b1 b2: Bool, Xor b1 b2 = TRUE -> Imp b1 (Not b2) = TRUE.
Proof.
intros x y H.
cut (x = Not y); try intro J.
rewrite <- J.
elim (bool_cases x); intro K;
rewrite -> K.
exact (imp_true_l TRUE).
exact (imp_false_l FALSE).
(* x = Not y *)
elim (bool_cases x); intro K.
rewrite -> K.
rewrite <- H.
rewrite -> K.
exact (xor_true_l y).
cut (y = TRUE); try intro J.
rewrite -> J.
rewrite -> not_true.
assumption.
rewrite <- H.
rewrite -> K.
symmetry.
exact (xor_false_l y).
Qed.

End BooleanAlgebra.
