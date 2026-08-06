Section IndexedBinaryTrees.

Parameter NodeTreeNat : forall n : nat, Set.
Parameter null : NodeTreeNat 0.
Parameter add : forall n m : nat, NodeTreeNat n -> NodeTreeNat m -> nat -> NodeTreeNat (n+m+1).

Definition tree_1node := add 0 0 null null 7.
Definition tree_2nodes := add 1 0 tree_1node null 6.
Definition tree_3nodes := add 0 2 null tree_2nodes 5.
Check tree_3nodes.
(*
  5
   \
    6
   /
  7
*)

Parameter NodeTreeGen : forall X:Set, forall n:nat, Set.
Parameter nullGen : forall X:Set, NodeTreeGen X 0.
Parameter addGen : forall X:Set, forall n m:nat, NodeTreeGen X n -> NodeTreeGen X m -> X -> NodeTreeGen X (n+m+1).

(* the same tree as above, to check the index *)
Definition tree_3nodes_generic :=
  addGen nat 0 2 (nullGen nat) (
    addGen nat 1 0 (
      addGen nat 0 0 (nullGen nat) (nullGen nat) 7 
    ) (nullGen nat) 6
  ) 5 : NodeTreeGen nat 3.
Check tree_3nodes_generic.
End IndexedBinaryTrees.
