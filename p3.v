(* Practico 2 *)

Section Ejercicio1.
Variable A B C: Set.

Definition term1_1 : (A->A->A)->A->A := 
  fun (x:A->A->A)(y:A) => y.
Check term1_1.

Lemma term1_1_tauto: (A->A->A)->A->A.
Proof.
  tauto.
Qed. 

Lemma term1_1_exact: (A->A->A)->A->A.
Proof.
  exact (fun (x:A->A->A)(y:A) => y).
Qed.

Definition term1_2 : (A->B)->(B->C)->A->B->C :=
  fun (f:A->B)(g:B->C)(x:A)(y:B) => (g (f x)).
Check term1_2.

Definition term1_3 : (A->B)->(A->B->C)->A->C :=
  fun (f:A->B)(g:A->B->C)(x:A) => (g x (f x)).
Check term1_3.

Definition term1_4 : (A->B)->((A->B)->C)->C :=
  fun (f:A->B)(g:(A->B)->C) => (g f).
Check term1_4.

End Ejercicio1.


Section Ejercicio2.
Variable A B C: Set.

(*[x:A->B->C][y:A][z:B]((x y)z)*)
Definition term2_1: (A->B->C)->A->B->C :=
  fun (x:A->B->C)(y:A)(z:B) => (x y z).
Check term2_1.

Definition term2_2: (B->C)->(A->B)->A->C :=
  fun (x:B->C)(y:A->B)(z:A) => (x (y z)).
Check term2_2.

Definition term2_3: B->(A->B->C)->A->C :=
  fun (z:B) => fun (x:A->B->C)(y:A) => (x y) z.
Check term2_3.

Definition term2_4: A->A :=
  (fun (x:(A->A)) => x) (fun (y:A) => y).
Check term2_4.

End Ejercicio2.


Section Ejercicio3.
Variable A B C: Set.

Definition apply: (A->B)->A->B :=
  fun (f:A->B)(x:A) => f x.
Check apply.

Definition o: (A->B)->(B->C)->A->C :=
  fun (f:A->B)(g:B->C) => fun (x:A) => g (f x).
Check o.

Definition twice: (A->A)->A->A :=
  fun (f:A->A)(x:A) => f (f x).
Check twice.


Definition applyGen: forall A B : Set, (A->B)->A->B :=
  fun (A:Set)(B:Set)(f:A->B)(x:A) => f x.
Check applyGen.

Definition oGen: forall A B C : Set, (A->B)->(B->C)->A->C :=
  fun (A B C:Set)(f:A->B)(g:B->C) => fun (x:A) => g (f x).
Check oGen.

Definition twiceGen: forall A : Set, (A->A)->A->A :=
  fun (A:Set)(f:A->A)(x:A) => f (f x).
Check twiceGen.


End Ejercicio3.


Section Ejercicio4.
Variable A: Set.

Definition id := fun (x:A) => x.

Theorem e4_1 : forall x:A, (o A A A id id) x = id x.
Proof.
  unfold o.
  unfold id.
  reflexivity.
Qed.

Theorem e4_2 : forall x:A, (o A A A id id) x = id x.
Proof.
  cbv delta.
  simpl.
  reflexivity.
Qed.

Theorem e4_3 : forall x:A, (o A A A id id) x = id x.
Proof.
  compute.
  reflexivity.
Qed.


End Ejercicio4.


Section Ejercicio5.

(* 5.1 *)
Definition opI (A: Set) (x: A) := x. (* forall A : Set, A -> A *)

Definition opK (A B: Set) (x: A) (y: B) := x. (* forall A B : Set, A -> B -> A *)

Definition opS (A B C: Set) (f: A->B->C) (g: A->B) (x: A) := ((f x) (g x)). (* forall A B C : Set, (A -> B -> C) -> (A -> B) -> A -> C *)

(* 5.2 *)
(* Para formalizar el siguiente lema, determine los tipos ?1 ... ?8 adecuados *)
Lemma e52 : forall A B : Set, opS A (B->A) A (opK A (B->A)) (opK A B) = opI A.
Proof.
  cbv delta beta.
  reflexivity.
Qed.

End Ejercicio5.


Section Ejercicio6.
Definition N := forall X : Set, X -> (X -> X) -> X.
Definition Zero (X : Set) (o : X) (f : X -> X) := o.
Definition Uno  (X : Set) (o : X) (f : X -> X) := f (Zero X o f).

(* 6.1 *)
Definition Dos  (X : Set) (o : X) (f : X -> X) := f (Uno X o f).

(* 6.2 *)
Definition Succ: N -> N :=
  fun (n : N) (X : Set) (o : X) (f : X -> X) => f (n X o f).
Check Succ.

Lemma succUno : Succ Uno = Dos.
Proof.
  cbv delta beta.
  reflexivity.
Qed.

(* 6.3 *)
Definition Plus (n m : N) : N
                := fun (X : Set) (o : X) (f : X -> X) => n X (m X o f) f.

(* Lo cambíe porque ++ ya estaba definido *)
Infix "+++" := Plus (left associativity, at level 94).

Lemma suma1: (Uno +++ Zero) = Uno.
Proof.
  compute.
  reflexivity.
Qed.

Lemma suma2: (Uno +++ Uno) = Dos.
Proof.
  compute.
  reflexivity.
Qed.

(* 6.4 *)
Definition Prod (n m : N) : N
                := fun (X:Set) (o:X) (f:X->X) => m X o (fun y:X => n X y f).


Infix "**" := Prod (left associativity, at level 94).

(* 6.5 *)
Lemma prod1 : (Uno ** Zero) = Zero.
Proof.
  compute.
  reflexivity.
Qed.

Lemma prod2: (Uno ** Dos) = Dos.
Proof.
  compute.
  reflexivity.
Qed.

End Ejercicio6.


Section Ejercicio7.
(* 7.1 *)
Definition Bool := forall X: Set, X->X->X.
Definition t: Bool := fun (X: Set) (x: X) (y: X) => x.
Definition f: Bool := fun (X: Set) (x: X) (y: X) => y.

(* 7.2 *)
Definition If: Bool->Bool->Bool->Bool :=
  fun (b T E: Bool) =>
    fun (X: Set) (x y: X) => b X (T X x y) (E X x y).

(* 7.3 *)
Definition Not (b: Bool): Bool
  := fun (X: Set) (x y: X) => b X y x.

Lemma CorrecNot : (Not t) = f /\ (Not f) = t.
Proof.
  compute.
  split; reflexivity.
Qed.

(* 7.4 *)
Definition And (a b: Bool): Bool
  := fun (X: Set) (x y: X) => a X (b X x y) y.

Definition And': Bool->Bool->Bool := (* ~a \/ ~b *)
  fun (a b: Bool) (X: Set) (x y: X) => (Not a) X y (Not b X y x).

(* 7.5 *)
Infix "&" := And (left associativity, at level 94).

Lemma CorrecAnd : (t & t) = t /\ (f & t) = f /\ (t & f) = f.
Proof.
  repeat split. (* ??? *)
Qed.

End Ejercicio7.



(* Ejercicio8 *)

Section ArrayNat.
Parameter ArrayNat : forall n:nat, Set.
Parameter empty    : ArrayNat 0.
Parameter add      : forall n:nat, nat -> ArrayNat n -> ArrayNat (n + 1).

(* 8.1 *)
Definition ej8_1: ArrayNat 1 := (add 0 (S 0) empty).
Check ej8_1.

(* 8.2 *)
Definition ej8_21: ArrayNat 2 := (add (S 0) 0 (add 0 0 empty)).
Check ej8_21.

Definition ej8_22: ArrayNat 4 := (
  add 3 1 (
  add 2 0 (
  add 1 1 (
  add 0 0 empty
)))).
Check ej8_22.

(* 8.3 *)
Parameter Concat : forall n m:nat, ArrayNat n -> ArrayNat m -> ArrayNat (plus n m).

(* 8.4 *)
Parameter Zip : forall n: nat, ArrayNat n -> ArrayNat n -> (nat->nat->nat) -> ArrayNat n.

(* 8.5 *)
Check ArrayNat.

(* 8.6 *)
Parameter ArrayGen : forall n:nat, forall X:Set, Set.
Parameter emptyGen : forall X:Set, ArrayGen 0 X.
Parameter addGen   : forall n:nat, forall X:Set, X -> ArrayGen n X -> ArrayGen (n + 1) X.
Parameter ZipGen   : forall n:nat, forall X:Set, ArrayGen n X -> ArrayGen n X -> (X->X->X) -> ArrayGen n X.

(* 8.7 *)
Parameter ArrayBool : forall n:nat, ArrayGen n bool.

End ArrayNat.


Section Ejercicio9.

Parameter MatrizNat : forall n m:nat, Set.

Parameter prod: forall n m o:nat, MatrizNat n m -> MatrizNat m o -> MatrizNat n o.
Parameter es_id: forall n m:nat, MatrizNat n m -> bool.
Parameter ins_fila: forall n m:nat, MatrizNat n m -> ArrayNat m -> MatrizNat (n+1) m.
Parameter ins_columna: forall n m:nat, MatrizNat n m -> ArrayNat n -> MatrizNat n (m+1).

Check MatrizNat.

End Ejercicio9.


Section Ejercicio10.

Parameter Array : Set -> nat -> Set.
Parameter emptyA : forall X : Set, Array X 0.
Parameter addA : forall (X : Set) (n : nat), X -> Array X n -> Array X (S n).

Parameter Matrix : Set -> nat -> Set.
Parameter emptyM : forall X: Set, Matrix X 0.
Parameter addM : forall X: Set, forall n: nat, Matrix X n -> Array X (S n) -> Matrix X (S n).

Definition M1 := addM nat 0 (emptyM nat) (addA nat 0 1 (emptyA nat)). (* matriz de una columna *)
Definition M2 := addM nat 1 M1 (addA nat 1 2 (addA nat 0 2 (emptyA nat))). (* matriz de dos columnas *) 
Definition M3 := addM nat 2 M2 (addA nat 2 3 (addA nat 1 3 (addA nat 0 3 (emptyA nat)))). (* matriz de tres columnas *)

Check M3.

End Ejercicio10.


Section Ejercicio11.

Parameter ABNat : forall n  : nat, Set.

(* 11.1 *)
Parameter emptyAB : ABNat 0.

(* 11.2 *)
Parameter addAB : forall n : nat, ABNat n -> ABNat n -> nat -> ABNat (n+1).

(* 11.3 *)
Definition AB1 := addAB 0 emptyAB emptyAB 7.
Definition AB2 := addAB 1 AB1 AB1 3.
Check AB2.

(* 11.4 *)
Parameter ABGen : forall X:Set, forall n  : nat, Set.
Parameter emptyABGen : forall X:Set, ABGen X 0.
Parameter addABGen : forall X:Set, forall n : nat, ABGen X n -> ABGen X n -> X -> ABGen X (n+1).

End Ejercicio11.


Section Ejercicio12.

(* 12.1 y .2 *)
Parameter AVLNat : forall n : nat, Set.
Parameter emptyAVL : AVLNat 0.
Parameter addAVL_1 : forall n : nat, AVLNat n -> AVLNat n -> nat -> AVLNat (n+1).
Parameter addAVL_2 : forall n : nat, AVLNat n -> AVLNat (n+1) -> nat -> AVLNat (n+2).
Parameter addAVL_3 : forall n : nat, AVLNat (n+1) -> AVLNat n -> nat -> AVLNat (n+2).

(* 12.3 *)
Definition AVL1 := addAVL_1 0 emptyAVL emptyAVL 1.
Definition AVL2 := addAVL_2 0 emptyAVL AVL1 2.
Check AVL2.

(* 12.4 *)
Parameter AVLGen : forall X:Set, forall n : nat, Set.
Parameter emptyAVLG : forall X:Set, AVLGen X 0.
Parameter addAVLG_1 : forall X:Set, forall n : nat, AVLGen X n -> AVLGen X n -> nat -> AVLGen X (n+1).
Parameter addAVLG_2 : forall X:Set, forall n : nat, AVLGen X n -> AVLGen X (n+1) -> nat -> AVLGen X (n+2).
Parameter addAVLG_3 : forall X:Set, forall n : nat, AVLGen X (n+1) -> AVLGen X n -> nat -> AVLGen X (n+2).

End Ejercicio12.


Section Ejercicio13.
Variable A B C: Set.

Lemma e13_1 : (A -> B -> C) -> B -> A -> C.
Proof.
  exact (fun (f:A->B->C)(y:B)(x:A) => f x y).
Qed.

Lemma e13_2 : (A -> B) -> (B -> C) -> A -> C.
Proof.
  exact (fun (f:A->B)(g:B->C)(x:A) => g (f x)).
Qed.

Lemma e13_3 : (A -> B -> C) -> (B -> A) -> B -> C.
Proof.
  exact (fun (f:A->B->C)(g:B->A)(x:B) => f (g x) x).
Qed.

End Ejercicio13.


Section Ejercicio14.
Variable A B C: Prop.

Lemma Ej314_1 : (A -> B -> C) -> A -> (A -> C) -> B -> C.
Proof.
  intros f a g b.
  exact (g a).
Qed.

Lemma Ej314_2 : A -> ~ ~ A.
Proof.
  unfold not.
  intros.
  exact (H0 H).
Qed.

Lemma Ej314_3 : (A -> B -> C) -> A -> B -> C.
Proof.
  exact (fun (f:A->B->C)(x:A)(y:B) => f x y).
Qed.

Lemma Ej314_4 : (A -> B) -> ~ (A /\ ~ B).
Proof.
  unfold not.
  intros.
  elim H0; intros.
  exact (H2 (H H1)).
Qed.

End Ejercicio14.



Section Ejercicio15.

Variable U : Set.
Variable e : U.
Variable A B : U -> Prop.
Variable P : Prop.
Variable R : U -> U -> Prop.

Lemma Ej315_1 : (forall x : U, A x -> B x) -> (forall x : U, A x) ->
forall x : U, B x.
Proof.
  intros.
  exact (H x (H0 x)).
Qed.

Lemma Ej315_2 : forall x : U, A x -> ~ (forall x : U, ~ A x).
Proof.
  unfold not.
  intros.
  exact (H0 x H).
Qed.

Lemma Ej315_3 : (forall x : U, P -> A x) -> P -> forall x : U, A x.
Proof.
  exact (fun (f:(forall x: U, P->A x))(y:P)(x:U) => f x y).
Qed.

Lemma Ej315_4 : (forall x y : U, R x y) -> forall x : U, R x x.
Proof.
  exact (fun (f:(forall x y: U, R x y))(x: U) => f x x).
Qed.

Lemma Ej315_5 : (forall x y: U, R x y -> R y x) ->
                 forall z : U, R e z -> R z e.
Proof.
  exact (fun (f:forall x y: U, R x y -> R y x)(z:U) => f e z).
Qed.

End Ejercicio15.

