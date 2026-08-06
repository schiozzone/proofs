Section PropositionalTerms.
Variable A B C: Set.

Lemma exchange_term : (A -> B -> C) -> B -> A -> C.
Proof.
  exact (fun (f:A->B->C)(y:B)(x:A) => f x y).
Qed.

Lemma compose_term : (A -> B) -> (B -> C) -> A -> C.
Proof.
  exact (fun (f:A->B)(g:B->C)(x:A) => g (f x)).
Qed.

Lemma contract_term : (A -> B -> C) -> (B -> A) -> B -> C.
Proof.
  exact (fun (f:A->B->C)(g:B->A)(x:B) => f (g x) x).
Qed.

End PropositionalTerms.


Section CompletingPropositionalProofs.
Variable A B C: Prop.

Lemma imp_shortcut_term : (A -> B -> C) -> A -> (A -> C) -> B -> C.
Proof.
  intros f a g b.
  exact (g a).
Qed.

Lemma nn_intro_term : A -> ~ ~ A.
Proof.
  unfold not.
  intros.
  exact (H0 H).
Qed.

Lemma imp_apply_term : (A -> B -> C) -> A -> B -> C.
Proof.
  exact (fun (f:A->B->C)(x:A)(y:B) => f x y).
Qed.

Lemma contraposition_and_term : (A -> B) -> ~ (A /\ ~ B).
Proof.
  unfold not.
  intros.
  elim H0; intros.
  exact (H2 (H H1)).
Qed.

End CompletingPropositionalProofs.



Section CompletingQuantifiedProofs.

Variable U : Set.
Variable e : U.
Variable A B : U -> Prop.
Variable P : Prop.
Variable R : U -> U -> Prop.

Lemma forall_imp_elim_term : (forall x : U, A x -> B x) -> (forall x : U, A x) ->
forall x : U, B x.
Proof.
  intros.
  exact (H x (H0 x)).
Qed.

Lemma forall_not_all_not_term : forall x : U, A x -> ~ (forall x : U, ~ A x).
Proof.
  unfold not.
  intros.
  exact (H0 x H).
Qed.

Lemma imp_forall_swap_term : (forall x : U, P -> A x) -> P -> forall x : U, A x.
Proof.
  exact (fun (f:(forall x: U, P->A x))(y:P)(x:U) => f x y).
Qed.

Lemma forall_pair_diag_term : (forall x y : U, R x y) -> forall x : U, R x x.
Proof.
  exact (fun (f:(forall x y: U, R x y))(x: U) => f x x).
Qed.

Lemma symmetry_at_point_term : (forall x y: U, R x y -> R y x) ->
                 forall z : U, R e z -> R z e.
Proof.
  exact (fun (f:forall x y: U, R x y -> R y x)(z:U) => f e z).
Qed.

End CompletingQuantifiedProofs.
