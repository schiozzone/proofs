Section IndexedBinaryTrees.

Parameter ABnat : forall n : nat, Set.
Parameter null : ABnat 0.
Parameter add : forall n m : nat, ABnat n -> ABnat m -> nat -> ABnat (n+m+1).

Definition AB_1 := add 0 0 null null 7.
Definition AB_2 := add 1 0 AB_1 null 6.
Definition AB_3 := add 0 2 null AB_2 5.
Check AB_3.
(*
  5
   \
    6
   /
  7
*)

Parameter ABGen : forall X:Set, forall n:nat, Set.
Parameter nullGen : forall X:Set, ABGen X 0.
Parameter addGen : forall X:Set, forall n m:nat, ABGen X n -> ABGen X m -> X -> ABGen X (n+m+1).

(* Mismo arbol que la parte anterior para verificar *)
Definition test :=
  addGen nat 0 2 (nullGen nat) (
    addGen nat 1 0 (
      addGen nat 0 0 (nullGen nat) (nullGen nat) 7 
    ) (nullGen nat) 6
  ) 5 : ABGen nat 3.
Check test.
End IndexedBinaryTrees.
