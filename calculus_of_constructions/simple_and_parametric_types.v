Section InhabitingSimpleTypes.
Variable A B C: Set.

Definition ignore_op : (A->A->A)->A->A := 
  fun (x:A->A->A)(y:A) => y.
Check ignore_op.

Lemma ignore_op_tauto: (A->A->A)->A->A.
Proof.
  tauto.
Qed. 

Lemma ignore_op_exact: (A->A->A)->A->A.
Proof.
  exact (fun (x:A->A->A)(y:A) => y).
Qed.

Definition compose_ignoring_last : (A->B)->(B->C)->A->B->C :=
  fun (f:A->B)(g:B->C)(x:A)(y:B) => (g (f x)).
Check compose_ignoring_last.

Definition apply_with_derived : (A->B)->(A->B->C)->A->C :=
  fun (f:A->B)(g:A->B->C)(x:A) => (g x (f x)).
Check apply_with_derived.

Definition apply_to_function : (A->B)->((A->B)->C)->C :=
  fun (f:A->B)(g:(A->B)->C) => (g f).
Check apply_to_function.

End InhabitingSimpleTypes.


Section TypingLambdaTerms.
Variable A B C: Set.

(* [x:A->B->C][y:A][z:B]((x y) z) *)
Definition eta_binary: (A->B->C)->A->B->C :=
  fun (x:A->B->C)(y:A)(z:B) => (x y z).
Check eta_binary.

Definition compose_flipped: (B->C)->(A->B)->A->C :=
  fun (x:B->C)(y:A->B)(z:A) => (x (y z)).
Check compose_flipped.

Definition apply_with_fixed_second: B->(A->B->C)->A->C :=
  fun (z:B) => fun (x:A->B->C)(y:A) => (x y) z.
Check apply_with_fixed_second.

Definition id_by_application: A->A :=
  (fun (x:(A->A)) => x) (fun (y:A) => y).
Check id_by_application.

End TypingLambdaTerms.


Section ApplyComposeTwice.
Variable A B C: Set.

Definition apply_fn: (A->B)->A->B :=
  fun (f:A->B)(x:A) => f x.
Check apply_fn.

Definition o: (A->B)->(B->C)->A->C :=
  fun (f:A->B)(g:B->C) => fun (x:A) => g (f x).
Check o.

Definition twice: (A->A)->A->A :=
  fun (f:A->A)(x:A) => f (f x).
Check twice.


Definition apply_fn_poly: forall A B : Set, (A->B)->A->B :=
  fun (A:Set)(B:Set)(f:A->B)(x:A) => f x.
Check apply_fn_poly.

Definition compose_poly: forall A B C : Set, (A->B)->(B->C)->A->C :=
  fun (A B C:Set)(f:A->B)(g:B->C) => fun (x:A) => g (f x).
Check compose_poly.

Definition twice_poly: forall A : Set, (A->A)->A->A :=
  fun (A:Set)(f:A->A)(x:A) => f (f x).
Check twice_poly.


End ApplyComposeTwice.


Section IdentityAndReduction.
Variable A: Set.

Definition id := fun (x:A) => x.

Theorem id_compose_unfold : forall x:A, (o A A A id id) x = id x.
Proof.
  unfold o.
  unfold id.
  reflexivity.
Qed.

Theorem id_compose_simpl : forall x:A, (o A A A id id) x = id x.
Proof.
  cbv delta.
  simpl.
  reflexivity.
Qed.

Theorem id_compose_compute : forall x:A, (o A A A id id) x = id x.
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
(* to state the lemma below, work out suitable types for ?1 ... ?8 *)
Lemma opS_opK_opK_is_opI : forall A B : Set, opS A (B->A) A (opK A (B->A)) (opK A B) = opI A.
Proof.
  cbv delta beta.
  reflexivity.
Qed.

End CombinatorsIKS.


Section ChurchNumerals.
Definition N := forall X : Set, X -> (X -> X) -> X.
Definition Zero (X : Set) (o : X) (f : X -> X) := o.
Definition One  (X : Set) (o : X) (f : X -> X) := f (Zero X o f).

(* 6.1 *)
Definition Two  (X : Set) (o : X) (f : X -> X) := f (One X o f).

(* 6.2 *)
Definition Succ: N -> N :=
  fun (n : N) (X : Set) (o : X) (f : X -> X) => f (n X o f).
Check Succ.

Lemma succ_one_is_two : Succ One = Two.
Proof.
  cbv delta beta.
  reflexivity.
Qed.

(* 6.3 *)
Definition Plus (n m : N) : N
                := fun (X : Set) (o : X) (f : X -> X) => n X (m X o f) f.

(* renamed because ++ was already defined *)
Infix "+++" := Plus (left associativity, at level 94).

Lemma add_one_zero: (One +++ Zero) = One.
Proof.
  compute.
  reflexivity.
Qed.

Lemma add_one_one: (One +++ One) = Two.
Proof.
  compute.
  reflexivity.
Qed.

(* 6.4 *)
Definition Prod (n m : N) : N
                := fun (X:Set) (o:X) (f:X->X) => m X o (fun y:X => n X y f).


Infix "**" := Prod (left associativity, at level 94).

(* 6.5 *)
Lemma mul_one_zero : (One ** Zero) = Zero.
Proof.
  compute.
  reflexivity.
Qed.

Lemma mul_one_two: (One ** Two) = Two.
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

Lemma Not_correct : (Not t) = f /\ (Not f) = t.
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

Lemma And_correct : (t & t) = t /\ (f & t) = f /\ (t & f) = f.
Proof.
  repeat split. (* ??? *)
Qed.

End ChurchBooleans.
