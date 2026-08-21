From proofs.inductive_definitions Require Import types.

Require Import Coq.Bool.Bool. (*Check diff_false_true .*)

Section BooleanFunctions.

(* The boolean connectives *)
Definition Or: bool -> bool -> bool :=
  fun a b:bool => match a with
    true => true
  | false => b
  end.

Definition And: bool -> bool -> bool :=
  fun a b:bool => match a with
    true => b
  | false => false
  end.

Definition Not: bool -> bool :=
  fun a:bool => match a with
    true => false
  | false => true
  end.

Definition Xor: bool -> bool -> bool :=
  fun a b:bool => match a with
    true => Not b
  | false => b
  end.

(* Emptiness test for lists *)
Definition is_nil (X:Set): list X -> Prop :=
  fun l:list X => match l with
    nil _ => True
  | cons _ _ _ => False
  end.

End BooleanFunctions.
Section ArithmeticFunctions.

Fixpoint sum (n m:nat){struct n}: nat :=
match n with
  O => m
| S p => S (sum p m)
end.

Fixpoint prod (n m:nat){struct n}: nat :=
match n with
  O => O
| S p => sum (prod p m) m
end.

Fixpoint pot (b e:nat){struct e}: nat :=
match e with
  O => S O
| S p => prod (pot b p) b
end.

Fixpoint leBool (n m:nat): bool :=
match n with
  O => true
| S a => match m with
    O => false
  | S b => leBool a b
  end
end.

End ArithmeticFunctions.
Section BooleanLaws.

(* Associativity and commutativity *)
Lemma And_assoc: forall a b c: bool, And (And a b) c = And a (And b c).
Proof.
destruct a; destruct b; destruct c;
compute; reflexivity.
Qed.

Lemma And_comm: forall a b: bool, And a b = And b a.
Proof.
destruct a; destruct b;
compute; reflexivity.
Qed.

Lemma Or_assoc: forall a b c: bool, Or (Or a b) c = Or a (Or b c).
Proof.
destruct a; destruct b; destruct c;
compute; reflexivity.
Qed.

Lemma Or_comm: forall a b: bool, Or a b = Or b a.
Proof.
destruct a; destruct b;
compute; reflexivity.
Qed.

(* Characterisation of And *)
Lemma And_true_iff: forall a b: bool, And a b = true <-> a = true /\ b = true.
Proof.
(* generates the four possible cases *)
destruct a; destruct b; simpl;
(* splits each <-> into two goals *)
unfold iff; split;
(* proves 5 cases *)
intro H; auto;
(*intro H; try rewrite <- H; repeat split;*)
(* proves the other 3 *)
elim H; auto.
(*elim H; intros I J; try rewrite <- I; try rewrite <- J; reflexivity.*)
Qed.

(* Characterisation of Or, false case *)
Lemma Or_false_iff: forall a b: bool, Or a b = false <-> a = false /\ b = false.
Proof.
intros a b; compute; case a; split; intro H; try split.
assumption.
case b; try assumption; try reflexivity.
elim H; intros I J; assumption.
reflexivity.
assumption.
elim H; intros I K; assumption.
Qed.

(* Characterisation of Or, true case *)
Lemma Or_true_iff: forall a b: bool, Or a b = true <-> a = true \/ b = true.
Proof.
intros a b; compute; case a; split; intro H.
left; reflexivity.
elim H; intro I; reflexivity.
right; assumption.
elim H; intro I.
case b. reflexivity. assumption.
assumption.
Qed.

(* Characterisation of Xor *)
Lemma Xor_true_iff: forall a b: bool, Xor a b = true <-> a <> b.
Proof.
intros a b; compute; case a; split.
case b; intros; absurd (false = true); auto.
case b; intros; auto; absurd (true = true); auto.
case b; intros; absurd (false = true); auto.
case b; intros; auto; absurd (false = false); auto.
Qed.

(* Involutivity of Not *)
Lemma Not_involutive: forall b: bool, Not (Not b) = b.
Proof.
intro b; compute; case b; auto.
Qed.

End BooleanLaws.
Section AdditionLaws.

Lemma sum_0: forall n: nat, sum n 0 = n /\ sum 0 n = n.
Proof.
intro n; elim n.
compute; auto.
intros m H; elim H; intros I J.
simpl; auto.
Qed.

Lemma sum_succ_r: forall n m: nat, sum n (S m) = sum (S n) m.
Proof.
intros n m; elim n.
simpl; auto.
simpl; intros p H; auto.
Qed.

Lemma sum_assoc: forall n m p: nat, sum n (sum m p) = sum (sum n m) p.
Proof.
intros n m p; elim n; simpl; auto.
Qed.

Lemma sum_comm: forall n m: nat, sum n m = sum m n.
Proof.
intros n m; elim n.
simpl; auto.
intros p H.
rewrite sum_succ_r.
simpl.
auto.
Qed.

End AdditionLaws.
