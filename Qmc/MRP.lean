module

public import Qmc.Basic.Combinatorics.SimpleGraph.Parsimony
public import Phylogenetics.Tree.SplitsEquivalence
public import Phylogenetics.Tree.Splits

/-!
# Matrix Representation with Parsimony on quartets (Snir, Rao 2010, Section 3, Observation 8)

MRP encodes each edge of an input tree, with the split `(A, B)` of its leaves, as a binary character:
`C(s) = 0` for `s ∈ A`, `1` for `s ∈ B`, `?` for the other taxa; it then seeks the tree of least
parsimony score for the matrix of these characters. On a quartet input, each quartet tree `ab|cd` is
one character, from its internal edge (`mrpCharacter`); its pendant edges code characters with one
taxon on a side, whose score is `1` on every tree (`parsimonyScore_pendant`), and Observation 8 is
about the characters that code quartets.

A tree over `X` is a tree whose leaves are in bijection with `X` (`def:tree`): a `SimpleGraph` that
is a tree, with an injective labelling `φ : X → W` whose image is the set of its vertices of degree
one (`IsPhylogeneticTree`). It satisfies the quartet tree `ab|cd` when one of its edges has `a, b` on
one side and `c, d` on the other (`def:quartet`): a split of
`Phylogenetics.SplitsEquivalence.splitSides` traces a cherry of the quartet tree (`SatisfiesQuartet`).

* **Observation 8** (`observation8`): the parsimony score of the character of a quartet tree is `1`
  if the tree satisfies the quartet tree, and `2` otherwise.
* `obs:8:mrp` (`mrpScore_eq`): the MRP score of a tree is `2|Q|` minus the number of quartet trees it
  satisfies, so that minimizing it maximizes quartet consistency.
-/

@[expose] public noncomputable section

namespace Qmc

open Finset Phylogenetics Phylogenetics.SplitsEquivalence
open scoped Classical

variable {W X : Type*} [Fintype W] [DecidableEq W] [DecidableEq X]

/-- `def:tree`: a phylogenetic tree over `X`, a tree whose leaves (vertices of degree one) are in
bijection with `X` through `φ`. -/
structure IsPhylogeneticTree (T : SimpleGraph W) [DecidableRel T.Adj] (φ : X → W) : Prop where
  isTree : T.IsTree
  injective : Function.Injective φ
  degree_eq_one : ∀ x, T.degree (φ x) = 1
  mem_range : ∀ w, T.degree w = 1 → w ∈ Set.range φ

/-- `def:quartet`: the tree `T` satisfies the quartet tree `q`: one of its edges has one cherry of `q`
on one side and the other cherry on the other side. -/
def SatisfiesQuartet (T : SimpleGraph W) (φ : X → W) (q : QuartetTree X) : Prop :=
  ∃ U ∈ splitSides T φ, ∃ B ∈ q.val, ∀ x ∈ q.taxa, x ∈ U ↔ x ∈ B

/-- A cherry of the quartet tree `q`, the taxa that MRP codes `0`. -/
def mrpCherry (q : QuartetTree X) : Finset X := Classical.epsilon fun B => B ∈ q.val

/-- `def:mrp`: the character of MRP that codes the quartet tree `q`: `0` (`false`) on a cherry, `1`
(`true`) on the other, `?` (`none`) elsewhere. -/
def mrpCharacter (q : QuartetTree X) (s : X) : Option Bool :=
  if s ∈ mrpCherry q then some false else if s ∈ q.taxa then some true else none

/-- **Observation 8** (`obs:8`). Let `T` be a tree over `X` and `M` the matrix of MRP. Then, for every
character `C` in `M`, the parsimony score of `C` w.r.t. `T` is `1` if the quartet coded for `C` is
satisfied by `T`. Otherwise it is `2`. -/
theorem observation8 {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    (hT : IsPhylogeneticTree T φ) (q : QuartetTree X) :
    T.parsimonyScore φ (mrpCharacter q) = if SatisfiesQuartet T φ q then 1 else 2 := by
  sorry

/-- A character with a single taxon `x` in the state `0` (`false`) and some taxon in the state `1`,
such as the character of a pendant edge of a quartet tree, has parsimony score `1` on every tree over
`X`: Observation 8 is about the characters of the internal edges, those that code the quartets. -/
theorem parsimonyScore_pendant {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    (hT : IsPhylogeneticTree T φ) {χ : X → Option Bool} {x : X} (hx : χ x = some false)
    (honly : ∀ z, z ≠ x → χ z ≠ some false) (hy : ∃ y, χ y = some true) :
    T.parsimonyScore φ χ = 1 := by
  sorry

/-- The MRP score of the tree `T` for the quartet trees `Q`: the total parsimony score of their
characters. -/
def mrpScore (T : SimpleGraph W) [DecidableRel T.Adj] (φ : X → W) (Q : Finset (QuartetTree X)) : ℕ :=
  ∑ q ∈ Q, T.parsimonyScore φ (mrpCharacter q)

/-- `obs:8:mrp`: "on a quartet input, the objective function that MRP tries to optimize, the MRP
score, is exactly the maximum quartet consistency score": the MRP score is `2|Q|` minus the number of
quartet trees satisfied by `T`. -/
theorem mrpScore_eq {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    (hT : IsPhylogeneticTree T φ) (Q : Finset (QuartetTree X)) :
    mrpScore T φ Q + (Q.filter (SatisfiesQuartet T φ)).card = 2 * Q.card := by
  sorry

/-- `obs:8:mrp`: a tree has a lower MRP score than another exactly when it satisfies more quartet
trees: MRP on quartets is maximum quartet consistency. -/
theorem mrpScore_le_iff {W' : Type*} [Fintype W'] [DecidableEq W'] {T : SimpleGraph W}
    [DecidableRel T.Adj] {φ : X → W} {T' : SimpleGraph W'} [DecidableRel T'.Adj] {φ' : X → W'}
    (hT : IsPhylogeneticTree T φ) (hT' : IsPhylogeneticTree T' φ') (Q : Finset (QuartetTree X)) :
    mrpScore T φ Q ≤ mrpScore T' φ' Q ↔
      (Q.filter (SatisfiesQuartet T' φ')).card ≤ (Q.filter (SatisfiesQuartet T φ)).card := by
  sorry

end Qmc
