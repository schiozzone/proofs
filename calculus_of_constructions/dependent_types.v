(* Length-indexed arrays of naturals, then generalised *)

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


Section MatricesOfNaturals.

Parameter MatrizNat : forall n m:nat, Set.

Parameter prod: forall n m o:nat, MatrizNat n m -> MatrizNat m o -> MatrizNat n o.
Parameter es_id: forall n m:nat, MatrizNat n m -> bool.
Parameter ins_fila: forall n m:nat, MatrizNat n m -> ArrayNat m -> MatrizNat (n+1) m.
Parameter ins_columna: forall n m:nat, MatrizNat n m -> ArrayNat n -> MatrizNat n (m+1).

Check MatrizNat.

End MatricesOfNaturals.


Section StaircaseMatrices.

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

End StaircaseMatrices.


Section CompleteBinaryTrees.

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

End CompleteBinaryTrees.


Section BalancedAVLTrees.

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

End BalancedAVLTrees.
