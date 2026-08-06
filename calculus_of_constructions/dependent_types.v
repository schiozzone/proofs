(* Length-indexed arrays of naturals, then generalised *)

Section ArrayNat.
Parameter ArrayNat : forall n:nat, Set.
Parameter empty    : ArrayNat 0.
Parameter add      : forall n:nat, nat -> ArrayNat n -> ArrayNat (n + 1).

(* 8.1 *)
Definition vec_one: ArrayNat 1 := (add 0 (S 0) empty).
Check vec_one.

(* 8.2 *)
Definition vec_zeros_2: ArrayNat 2 := (add (S 0) 0 (add 0 0 empty)).
Check vec_zeros_2.

Definition vec_0101: ArrayNat 4 := (
  add 3 1 (
  add 2 0 (
  add 1 1 (
  add 0 0 empty
)))).
Check vec_0101.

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


Section MatricesOfNaturals.

Parameter MatrixNat : forall n m:nat, Set.

Parameter prod: forall n m o:nat, MatrixNat n m -> MatrixNat m o -> MatrixNat n o.
Parameter is_identity: forall n m:nat, MatrixNat n m -> bool.
Parameter insert_row: forall n m:nat, MatrixNat n m -> ArrayNat m -> MatrixNat (n+1) m.
Parameter insert_col: forall n m:nat, MatrixNat n m -> ArrayNat n -> MatrixNat n (m+1).

Check MatrixNat.

End MatricesOfNaturals.


Section StaircaseMatrices.

Parameter Array : Set -> nat -> Set.
Parameter emptyA : forall X : Set, Array X 0.
Parameter addA : forall (X : Set) (n : nat), X -> Array X n -> Array X (S n).

Parameter Matrix : Set -> nat -> Set.
Parameter emptyM : forall X: Set, Matrix X 0.
Parameter addM : forall X: Set, forall n: nat, Matrix X n -> Array X (S n) -> Matrix X (S n).

Definition stair_1 := addM nat 0 (emptyM nat) (addA nat 0 1 (emptyA nat)). (* one-column matrix *)
Definition stair_2 := addM nat 1 stair_1 (addA nat 1 2 (addA nat 0 2 (emptyA nat))). (* two-column matrix *) 
Definition stair_3 := addM nat 2 stair_2 (addA nat 2 3 (addA nat 1 3 (addA nat 0 3 (emptyA nat)))). (* three-column matrix *)

Check stair_3.

End StaircaseMatrices.


Section CompleteBinaryTrees.

Parameter CTreeNat : forall n  : nat, Set.

(* 11.1 *)
Parameter emptyCTree : CTreeNat 0.

(* 11.2 *)
Parameter addCTree : forall n : nat, CTreeNat n -> CTreeNat n -> nat -> CTreeNat (n+1).

(* 11.3 *)
Definition complete_1 := addCTree 0 emptyCTree emptyCTree 7.
Definition complete_2 := addCTree 1 complete_1 complete_1 3.
Check complete_2.

(* 11.4 *)
Parameter CTreeGen : forall X:Set, forall n  : nat, Set.
Parameter emptyCTreeGen : forall X:Set, CTreeGen X 0.
Parameter addCTreeGen : forall X:Set, forall n : nat, CTreeGen X n -> CTreeGen X n -> X -> CTreeGen X (n+1).

End CompleteBinaryTrees.


Section BalancedAVLTrees.

(* 12.1 y .2 *)
Parameter AVLNat : forall n : nat, Set.
Parameter emptyAVL : AVLNat 0.
Parameter addAVL_1 : forall n : nat, AVLNat n -> AVLNat n -> nat -> AVLNat (n+1).
Parameter addAVL_2 : forall n : nat, AVLNat n -> AVLNat (n+1) -> nat -> AVLNat (n+2).
Parameter addAVL_3 : forall n : nat, AVLNat (n+1) -> AVLNat n -> nat -> AVLNat (n+2).

(* 12.3 *)
Definition avl_1 := addAVL_1 0 emptyAVL emptyAVL 1.
Definition avl_2 := addAVL_2 0 emptyAVL avl_1 2.
Check avl_2.

(* 12.4 *)
Parameter AVLGen : forall X:Set, forall n : nat, Set.
Parameter emptyAVLG : forall X:Set, AVLGen X 0.
Parameter addAVLG_1 : forall X:Set, forall n : nat, AVLGen X n -> AVLGen X n -> nat -> AVLGen X (n+1).
Parameter addAVLG_2 : forall X:Set, forall n : nat, AVLGen X n -> AVLGen X (n+1) -> nat -> AVLGen X (n+2).
Parameter addAVLG_3 : forall X:Set, forall n : nat, AVLGen X (n+1) -> AVLGen X n -> nat -> AVLGen X (n+2).

End BalancedAVLTrees.
