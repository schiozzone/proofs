(* Practico 2 *)

Section Ejercicio1.


Variable U  : Set.
Variable A B: U -> Prop.
Variable P Q: Prop.
Variable R S: U -> U -> Prop.

Theorem e11 : (forall x:U, A(x)) -> forall y:U, A(y).
Proof.
intro H.
apply H.  
Qed.

Theorem e12 : (forall x y:U, (R x y)) -> forall x y:U, (R y x).
Proof.
intro H.
intro z.
intro x.
apply H.
Qed.


Theorem e13 : (forall x: U, ((A x)->(B x)))
                        -> (forall y:U, (A y))
                          -> (forall z:U, (B z)).
Proof.
intros H I.
intro x.
apply H.
apply I.
Qed.


End Ejercicio1.



Section Ejercicio2.

Variable U  : Set.
Variable A B: U -> Prop.
Variable P Q: Prop.
Variable R S: U -> U -> Prop.


Theorem e21 : (forall x:U, ((A x)-> ~(forall x:U, ~ (A x)))).
Proof.
intro x.
intro H.
intro I.
absurd (A x).
apply I.
apply H.
Qed.

Theorem e22 : (forall x y:U, ((R x y)))-> (forall x:U, (R x x)).
Proof.
intro H.
intro x.
apply H.
Qed.

Theorem e23 : (forall x:U, ((P -> (A x))))
                        -> (P -> (forall x: U, (A x))).
Proof.
intros H I.
intro x.
apply H.
apply I.
Qed.


Theorem e24 : (forall x:U, ((A x) /\ (B x)))
                        -> (forall x:U, (A x))
                          -> (forall x:U, (B x)).
Proof.
intros H I.
intro x.
apply H.  
Qed.


Theorem e25 : (forall x:U, (A x)) \/ (forall x:U, (B x)) -> 
                      forall x:U, ~(~(A x) /\ ~(B x)).
Proof.
intro H.
intro x.
elim H.
intros I J.
absurd (A x).
apply J. apply I.
intros I J.
absurd (B x).
apply J. apply I.
Qed.


End Ejercicio2.



Section Ejercicio3.

Variable U   : Set.
Variable A B : U -> Prop.
Variable P Q : Prop.
Variable R S : U -> U -> Prop.

Definition H1 := forall x:U, (R x x).
Definition H2 := forall x y z:U, (R x y) /\ (R x z) -> (R y z).

Definition Reflexiva := forall x:U, (R x x).
Definition Simetrica := forall x y:U, (R x y) -> (R y x).
Definition Transitiva := forall x y z:U, (R x y) /\ (R y z) -> (R x z).

Theorem e231: H1 /\ H2 -> Reflexiva /\ Simetrica /\ Transitiva.
Proof.
intro H.
split.
apply H.

split. elim H.
unfold H1. unfold H2. unfold Simetrica.
intros I J.
intros z y.
intro K.
apply (J z).
split. apply K. apply I.

elim H.
unfold H1. unfold H2. unfold Transitiva.
intros I J.
intros y x z.
intro K.
apply (J x).
split. elim K. intros L M.
apply (J y x y). split.
apply L. apply I.
apply K.
Qed.

Definition Irreflexiva := forall x:U, ~(R x x).
Definition Asimetrica := forall x y:U, (R x y) -> ~(R y x).
 
Lemma e232 : Asimetrica -> Irreflexiva.
Proof.
unfold Asimetrica.
unfold Irreflexiva.
intro H.
intro x.
intro I.
absurd (R x x).
apply H.
apply I.
apply I.
Qed.

End Ejercicio3.



Section Ejercicio4.

Variable U : Set.
Variable A B : U->Prop.
Variable R : U->U->Prop.

Theorem e41: (exists x:U, exists y:U, (R x y)) -> 
                exists y:U, exists x:U, (R x y).
Proof.
intro H.
elim H.
intro x.
intro I.
elim I.
intro y.
intro J.
exists y.
exists x.
apply J.
Qed.

Theorem e42: (forall x:U, A(x)) -> 
                ~ exists x:U, ~ A(x).
Proof.
intro H.
intro I.
elim I.
intro x.
intro J.
absurd (A x).
apply J. apply H.
Qed.

Theorem e43: (exists x:U, ~(A x)) -> 
                ~(forall x:U, (A x)).
Proof.
intros H I. elim H. intros x J.
absurd (A x).
apply J.
apply I.
Qed.

Theorem e44: (forall x:U, ((A x) /\ (B x)))
                -> (forall x:U, (A x)) /\ (forall x:U, (B x)).
Proof.
intro H.
split.
intro x.
apply H.
intro x.
apply H.
Qed.

Theorem e45: (exists x:U, (A x \/ B x))->
                (exists x:U, A x) \/ (exists x:U, B x).
Proof.
intro H.
elim H.
intros x I.
elim I.

intro J. left. exists x. apply J.
intro J. right. exists x. apply J.
Qed.

Theorem e46: (forall x:U, A x) \/ (forall y:U, B y) 
                -> forall z:U, A z \/ B z.
Proof.
intros H x.
elim H.

intro I. left. apply I.
intro I. right. apply I.
Qed.



End Ejercicio4.



Section Ejercicio5.

Variable nat      : Set.
Variable S        : nat -> nat.
Variable a b c    : nat.
Variable odd even : nat -> Prop.
Variable P Q      : nat -> Prop.
Variable f        : nat -> nat.

Theorem e51: forall x:nat, exists y:nat, (P(x)->P(y)).
Proof.
intro x.
exists x.
intro H. apply H.
Qed.

Theorem e52: exists x:nat, (P x)
                            -> (forall y:nat, (P y)->(Q y))
                               -> (exists z:nat, (Q z)).
Proof.
exists a.
intros H I.
exists a.
apply I.
apply H.
Qed.


Theorem e53: even(a) -> (forall x:nat, (even(x)->odd (S(x)))) -> exists y: nat, odd(y).
Proof.
intros H I.
exists (S a).
apply I.
apply H.
Qed.


Theorem e54: (forall x:nat, P(x) /\ odd(x) ->even(f(x)))
                            -> (forall x:nat, even(x)->odd(S(x)))
                            -> even(a)
                            -> P(S(a))
                            -> exists z:nat, even(f(z)).
Proof.
intros H I J K.
exists (S a).
apply H.
split.
apply K.
apply I.
apply J.
Qed.

End Ejercicio5.



Section Ejercicio6.

Variable nat : Set.
Variable S   : nat -> nat.
Variable le  : nat -> nat -> Prop.
Variable f   : nat -> nat.
Variable P   : nat -> Prop.

Axiom le_n: forall n:nat, (le n n).
Axiom le_S: forall n m:nat, (le n m) -> (le n (S m)).
Axiom monoticity: forall n m:nat, (le n m) -> (le (f n) (f m)).


Lemma le_x_Sx: forall x:nat, (le x (S x)).
Proof.
intro x.
apply le_S.
apply le_n.
Qed.

Lemma le_x_SSx: forall x:nat, (le x (S (S x))).
Proof.
intro x.
apply le_S.
apply le_S.
apply le_n.
Qed.

Theorem T1: forall a:nat, exists b:nat, (le (f a) b).
Proof.
intro a.
exists (S (S (S (S (S (f a)))))).
repeat apply le_S.
apply monoticity.
apply le_n.
Qed.

End Ejercicio6.



Section Ejercicio7.

Variable U   : Set.
Variable A B : U -> Prop.

Theorem e71: (forall x:U, ((A x) /\ (B x)))
                       -> (forall x:U, (A x)) /\ (forall x:U, (B x)).
Proof.
intro H; split; intro x; apply H.
Qed.

Theorem e72: (exists x:U, (A x \/ B x))->(exists x:U, A x )\/(exists x:U, B x).
Proof.
intro H; elim H; intros x I; elim I; intro J; [left | right]; exists x; apply J.
Qed.

Theorem e73: (forall x:U, A x) \/ (forall y:U, B y) -> forall z:U, A z \/ B z.
Proof.
intros H x; elim H; intro I; [left | right]; apply I.
Qed.

End Ejercicio7.


Section Ejercicio8.

Variables U : Set.
Variables T V : U -> Prop.
Variables R : U -> U -> Prop.

Theorem e81: (exists y : U, forall x : U, R x y) -> forall x : U, exists y : U, R x y.
Proof.
intros H x.
elim H.
intros y I.
exists y.
apply I.
Qed.

Theorem e82:
  (exists x:U, True) /\ (forall x:U, (T x) \/ (V x))
    -> (exists z:U, (T z)) \/ (exists w:U, (V w)).
Proof.
intro H. elim H.
intros I J.
elim I.
intros x K.
cut (T x \/ V x).
intro L.
elim L; intro M; [left | right]; exists x; apply M.
apply J.
Qed.

(* 
Parte 8.3.
La proposición (exists x:U, True) no es necesara.
Se puede usar una variable en U en su lugar.
*)

Variables a : U.

Theorem e83:
  (forall x:U, (T x) \/ (V x))
    -> (exists z:U, (T z)) \/ (exists w:U, (V w)).
Proof.
intro H;
cut (T a \/ V a).
intro I.
elim I; intro L; [left | right]; exists a; apply L.
apply H.
Qed.

End Ejercicio8.




Section Ejercicio9.
Require Import Classical.
Variables U : Set.
Variables A : U -> Prop.

Lemma not_ex_not_forall: (~exists x :U, ~A x) -> (forall x:U, A x).
Proof.
intro H.
intro x.
elim (classic (A x)); intro I.
apply I.
elim H.
exists x.
apply I.
Qed.

Lemma not_forall_ex_not: (~forall x :U, A x) -> (exists x:U,  ~A x).
Proof.
intro H.
elim (classic (exists x: U, ~(A x))); intro I.
apply I.
cut (forall x:U, A x).
intro J.
absurd (forall x:U, A x). apply H. apply J.
apply not_ex_not_forall.
apply I.
Qed.

End Ejercicio9.



Section Ejercicio10.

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

End Ejercicio10.



Section Ejercicio11.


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

End Ejercicio11.