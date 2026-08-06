Section InductiveTypes.

(* Parametric lists and binary trees *)
Inductive list (X:Set): Set :=
  nil: list X
| cons: X -> list X -> list X.

Inductive bintree (X:Set): Set :=
  leaf: X -> bintree X
| tree: X -> bintree X -> bintree X -> bintree X.

(* Length-indexed arrays and matrices *)
Inductive Array (X:Set): nat -> Set :=
  empty: Array X 0
| add: forall n:nat, X -> Array X n -> Array X (S n).

Inductive Matrix (X:Set): nat -> nat -> Set :=
  single_col: forall n:nat, Array X n -> Matrix X n 1
| add_col: forall n m:nat, Matrix X n m -> Array X n -> Matrix X n (S m).

(* Order on the naturals *)
Inductive leq: nat -> nat -> Prop :=
  leq0: forall n:nat, leq 0 n
| leqn: forall n m:nat, leq n m -> leq (S n) (S m).

(* Equality of lists, lifted from equality of elements *)
Inductive eq_list (A:Set): list A -> list A -> Prop :=
  eq_list_nil: eq_list A (nil A) (nil A)
| eq_list_cons: forall x y:A, forall a b:list A,
    (x = y) /\ (eq_list A a b) ->
    eq_list A (cons A x a) (cons A y b).

(* Sortedness with respect to a relation R *)
Inductive sorted (A:Set)(R:A->A->Prop): list A -> Prop :=
  sorted_nil: sorted A R (nil A)
| sorted_one: forall x:A, sorted A R (cons A x (nil A))
| sorted_two: forall x y:A, forall l:list A,
  (R x y) /\ (sorted A R (cons A y l)) ->
  sorted A R (cons A x (cons A y l)).

(* Mirror image of a binary tree *)
Inductive mirror (A:Set): bintree A -> bintree A -> Prop :=
  mirror_leaf: forall a:A, mirror A (leaf A a) (leaf A a)
| mirror_tree: forall a:A, forall x1 y1 x2 y2:bintree A,
  (mirror A x1 x2) /\ (mirror A y1 y2) ->
  mirror A (tree A a x1 y1) (tree A a y2 x2).

(* Structural isomorphism of binary trees *)
Inductive isomorphic (A:Set): bintree A -> bintree A -> Prop :=
  isomorphic_leaf: forall a b:A, isomorphic A (leaf A a) (leaf A b)
| isomorphic_tree: forall a b:A, forall x1 x2 y1 y2:bintree A,
  (isomorphic A x1 x2) /\ (isomorphic A y1 y2) ->
  isomorphic A (tree A a x1 y1) (tree A b x2 y2).

(* General finitary trees, defined mutually with forests *)
Inductive Gtree (A B:Set): Set :=
  gleaf: A -> Gtree A B
| gnode: B -> forest A B -> Gtree A B
with forest (A B:Set): Set :=
  fnil: forest A B
| fcons: forest A B -> Gtree A B -> forest A B.

End InductiveTypes.
