module

public import Phylogenetics.Tree.Splice

/-!
# The measures of accuracy (Snir, Rao 2010, Sections 3.1 and 3.2)

Trees are given by the sides of their splits, both on the taxa `V`. An internal edge is a pair of
sides with two taxa or more each (`Phylogenetics.internalSides` holds both sides).

* The false positive and false negative rates (`fpRate`, `fnRate`): the internal edges of the
  estimated tree `T` missing from the model tree `T₀`, over the internal edges of `T`; and those of
  `T₀` missing from `T`, over the internal edges of `T₀`. "the RF error rate is the average of these
  two error rates": the paper does not define the RF rate; normalized by the internal edges of both
  trees (`rfRate`), it is their average when the two trees have as many internal edges
  (`rfRate_eq_average`, binary trees on the same taxa for one), and not in general
  (`rfRate_ne_average`).
* The MAST score and distance (`mastScore`, `mastDistance`): the largest set of taxa on which the two
  trees agree, and `1` minus its share of the taxa; distance `0` makes the trees identical
  (`eq_of_mastDistance_eq_zero`).
* Section 3.2: "an edge high up near the root is a member in the central path of `O(n⁴)` quartets
  while on the other extreme, low edges near the leaves are members in only `O(n²)` quartets (note
  that pendant edges are not members in any central path)": the edge `A | Aᶜ` is on the central path
  of a quartet tree exactly when its sides meet the quartet's taxa in its cherries, which happens for
  `C(|A|, 2) C(|Aᶜ|, 2)` quartet trees (`card_bipartitionQuartets`).
-/

@[expose] public noncomputable section

namespace Qmc

open Finset Phylogenetics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of internal edges of `T`. -/
def internalEdges (T : Finset (Finset V)) : ℕ := (internalSides T).card / 2

/-- The internal edges of `T` missing from `T₀`. -/
def missingEdges (T T₀ : Finset (Finset V)) : ℕ := (internalSides T \ internalSides T₀).card / 2

/-- `def:eval`: the false positive rate of the estimated tree `T` against the model tree `T₀`: its
internal edges missing from `T₀`, over its internal edges. -/
def fpRate (T T₀ : Finset (Finset V)) : ℝ := (missingEdges T T₀ : ℝ) / internalEdges T

/-- `def:eval`: the false negative rate: the internal edges of `T₀` missing from `T`, over those of
`T₀`. -/
def fnRate (T T₀ : Finset (Finset V)) : ℝ := (missingEdges T₀ T : ℝ) / internalEdges T₀

/-- The RF rate: the Robinson-Foulds distance (the internal edges of either tree missing from the
other) over the internal edges of both trees. -/
def rfRate (T T₀ : Finset (Finset V)) : ℝ :=
  ((missingEdges T T₀ + missingEdges T₀ T : ℕ) : ℝ) / (internalEdges T + internalEdges T₀ : ℕ)

/-- `s3.1:rf`: "We note that the RF error rate is the average of these two error rates", when the
two trees have as many internal edges, as two binary trees on the same taxa do. -/
theorem rfRate_eq_average {T T₀ : Finset (Finset V)} (h : internalEdges T = internalEdges T₀) :
    rfRate T T₀ = (fpRate T T₀ + fnRate T T₀) / 2 := by
  sorry

/-- `s3.1:rf`: with different numbers of internal edges, the RF rate is not the average of the FP and
FN rates: on five taxa, the tree with the one internal edge `12 | 345` against the binary tree with
the internal edges `12 | 345` and `123 | 45` has the FP rate `0`, the FN rate `1/2` and the RF rate
`1/3`. -/
theorem rfRate_ne_average :
    ∃ T T₀ : Finset (Finset (Fin 5)), IsUnrootedTree T ∧ IsUnrootedTree T₀ ∧
      0 < internalEdges T ∧ 0 < internalEdges T₀ ∧
      rfRate T T₀ ≠ (fpRate T T₀ + fnRate T T₀) / 2 := by
  sorry

/-- The tree `T` induced on the taxa `A`, `T|A`: the sides of `T` restricted to `A`. -/
def restrictTo (T : Finset (Finset V)) (A : Finset V) : Finset (Finset A) :=
  pullTree (fun x : A => x.1) T

open scoped Classical in
/-- `def:eval`: the MAST score of two trees on `V`: the size of the largest set of taxa `S` with
`T₁|S = T₂|S`. -/
def mastScore (T₁ T₂ : Finset (Finset V)) : ℕ :=
  (univ.filter fun A : Finset V => restrictTo T₁ A = restrictTo T₂ A).sup card

/-- `def:eval`: the MAST distance: `1` minus the MAST score over the number of common taxa. -/
def mastDistance (T₁ T₂ : Finset (Finset V)) : ℝ :=
  1 - (mastScore T₁ T₂ : ℝ) / Fintype.card V

/-- `def:eval`: "the MAST error rate, which is the percentage of the taxa that must be removed from
both trees, in order to make the two trees identical". -/
def mastErrorRate (T₁ T₂ : Finset (Finset V)) : ℝ :=
  ((Fintype.card V - mastScore T₁ T₂ : ℕ) : ℝ) / Fintype.card V

/-- `s3.1:mast-error`: the MAST error rate is the MAST distance. -/
theorem mastErrorRate_eq_mastDistance [Nonempty V] (T₁ T₂ : Finset (Finset V)) :
    mastErrorRate T₁ T₂ = mastDistance T₁ T₂ := by
  sorry

/-- `s3.1:mast0`: "Note that if the MAST distance between two trees is 0, then the two trees are
identical." -/
theorem eq_of_mastDistance_eq_zero [Nonempty V] {T₁ T₂ : Finset (Finset V)}
    (h₁ : IsUnrootedTree T₁) (h₂ : IsUnrootedTree T₂) (h : mastDistance T₁ T₂ = 0) : T₁ = T₂ := by
  sorry

/-- `s3.2:central`: the quartet trees on whose central path the edge `A | Aᶜ` lies (its sides meet
their taxa in their cherries) number `C(|A|, 2) C(|Aᶜ|, 2)`. -/
theorem card_bipartitionQuartets (A : Finset V) :
    (bipartitionQuartets A).card = A.card.choose 2 * Aᶜ.card.choose 2 := by
  sorry

/-- `s3.2:central`: a pendant edge is on no central path; an edge with two taxa on one side is on
`C(n - 2, 2) ≤ n²` of them, and every edge on at most `n⁴`. -/
theorem card_bipartitionQuartets_bounds (A : Finset V) :
    (A.card = 1 → (bipartitionQuartets A).card = 0) ∧
      (A.card = 2 → (bipartitionQuartets A).card = (Fintype.card V - 2).choose 2 ∧
        (bipartitionQuartets A).card ≤ Fintype.card V ^ 2) ∧
      (bipartitionQuartets A).card ≤ Fintype.card V ^ 4 := by
  sorry

end Qmc
