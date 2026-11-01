# Rocq proofs

Collection of Rocq proofs for various theorems. These are proofs I've written over time, starting in 2024, grouped loosely by topic. Some have self-imposed limitations like "only using xyz tactic". The originals have been renamed and translated to English for this repo, but the proofs remain the same.

## Folder structure

These are listed in natural order (of increasing complexity).

```
propositional_calculus/
    minimal_logic.v
    constructive.v
    classical.v
    translation.v
predicate_calculus/
    quantifiers.v
    equality.v
calculus_of_constructions/
    simple_and_parametric_types.v
    curry_howard.v
    dependent_types.v
    indexed_binary_trees.v
inductive_definitions/
    types.v
    booleans_and_arithmetic.v
    expressions.v
    lists.v
    trees.v
    inversion.v
    boolean_expressions.v
    while_language.v
    list_removal.v
    assignment_language.v
program_proofs/
    specifications_and_extraction.v
    decidability.v
    well_founded_orders.v
```

## Build

To build the code run:

> opam exec -- rocq makefile -f _CoqProject -o Makefile.coq

> opam exec -- make -f Makefile.coq