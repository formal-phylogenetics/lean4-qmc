# General mathematics

Definitions and lemmas that need nothing but Mathlib, filed by field as Mathlib files them and
named as Mathlib would name them. They import only Mathlib.

| Module | Holds |
| --- | --- |
| [`Combinatorics/SimpleGraph/Parsimony.lean`](Combinatorics/SimpleGraph/Parsimony.lean) | The parsimony score of a character on a graph with labelled vertices ([`SimpleGraph.parsimonyScore`](Combinatorics/SimpleGraph/Parsimony.lean#L43)): the least number of edges whose ends have different states, over the assignments of states that agree with the character, missing states free (the small parsimony problem; Fitch 1971 for two states). Observation 8 uses it. |

Parsimony is a foundation that the collection's library lacks; the score moves up the tree, to the
lowest node above every repository that uses it, when a second one needs it (lean4-phylogenetics,
docs/CONVENTIONS.md, Section 4).
