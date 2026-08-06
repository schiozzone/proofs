Section InhabitingSimpleTypes.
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

End InhabitingSimpleTypes.


Section TypingLambdaTerms.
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

End TypingLambdaTerms.


Section ApplyComposeTwice.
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


End ApplyComposeTwice.


Section IdentityAndReduction.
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


End IdentityAndReduction.


Section CombinatorsIKS.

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

End CombinatorsIKS.


Section ChurchNumerals.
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

End ChurchNumerals.


Section ChurchBooleans.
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

End ChurchBooleans.
