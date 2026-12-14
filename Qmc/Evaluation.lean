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
  unfold rfRate fpRate fnRate
  rw [h]
  push_cast
  ring

/-- `s3.1:rf`: with different numbers of internal edges, the RF rate is not the average of the FP and
FN rates: on five taxa, the tree with the one internal edge `12 | 345` against the binary tree with
the internal edges `12 | 345` and `123 | 45` has the FP rate `0`, the FN rate `1/2` and the RF rate
`1/3`. -/
theorem rfRate_ne_average :
    ∃ T T₀ : Finset (Finset (Fin 5)), IsUnrootedTree T ∧ IsUnrootedTree T₀ ∧
      0 < internalEdges T ∧ 0 < internalEdges T₀ ∧
      rfRate T T₀ ≠ (fpRate T T₀ + fnRate T T₀) / 2 := by
  let T : Finset (Finset (Fin 5)) := {{0}, {1}, {2}, {3}, {4}, {1, 2, 3, 4}, {0, 2, 3, 4},
    {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}, {0, 1}, {2, 3, 4}}
  let T₀ : Finset (Finset (Fin 5)) := {{0}, {1}, {2}, {3}, {4}, {1, 2, 3, 4}, {0, 2, 3, 4},
    {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}, {0, 1}, {2, 3, 4}, {0, 1, 2}, {3, 4}}
  have h5 : 2 ≤ Fintype.card (Fin 5) := by simp
  have hT : internalEdges T = 1 := by decide
  have hT₀ : internalEdges T₀ = 2 := by decide
  have hm : missingEdges T T₀ = 0 := by decide
  have hm₀ : missingEdges T₀ T = 1 := by decide
  refine ⟨T, T₀,
    (isUnrootedTree_iff h5 _).2 ⟨by decide, by decide, by decide, by decide, by decide⟩,
    (isUnrootedTree_iff h5 _).2 ⟨by decide, by decide, by decide, by decide, by decide⟩,
    by rw [hT]; norm_num, by rw [hT₀]; norm_num, ?_⟩
  unfold rfRate fpRate fnRate
  rw [hT, hT₀, hm, hm₀]
  norm_num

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
  have hle : mastScore T₁ T₂ ≤ Fintype.card V := Finset.sup_le fun A _ => card_le_univ A
  have hpos : (Fintype.card V : ℝ) ≠ 0 := by positivity
  unfold mastErrorRate mastDistance
  rw [Nat.cast_sub hle, sub_div, div_self hpos]

/-- A side of an unrooted tree on `V` is recovered from the restriction of the tree to all of
`V`. -/
theorem mem_restrictTo_univ_iff {T : Finset (Finset V)} (hT : IsUnrootedTree T) {A : Finset V} :
    (univ.filter fun y : (univ : Finset V) => y.1 ∈ A) ∈ restrictTo T univ ↔ A ∈ T := by
  unfold restrictTo
  rw [mem_pullTree]
  constructor
  · rintro ⟨⟨C, hC, hCA⟩, -, -⟩
    have hCA' : C = A := by
      ext x
      have := congrArg
        (fun S : Finset (univ : Finset V) => (⟨x, mem_univ x⟩ : (univ : Finset V)) ∈ S) hCA
      simpa using this
    exact hCA' ▸ hC
  · intro hA
    obtain ⟨a, ha⟩ := hT.nonempty_of_mem hA
    obtain ⟨b, hb⟩ := hT.nonempty_of_mem (hT.compl_mem hA)
    exact ⟨⟨A, hA, rfl⟩, ⟨⟨a, mem_univ a⟩, by simpa using ha⟩, ⟨⟨b, mem_univ b⟩, by simpa using hb⟩⟩

/-- `s3.1:mast0`: "Note that if the MAST distance between two trees is 0, then the two trees are
identical." -/
theorem eq_of_mastDistance_eq_zero [Nonempty V] {T₁ T₂ : Finset (Finset V)}
    (h₁ : IsUnrootedTree T₁) (h₂ : IsUnrootedTree T₂) (h : mastDistance T₁ T₂ = 0) : T₁ = T₂ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hscore : mastScore T₁ T₂ = Fintype.card V := by
    have hne : (Fintype.card V : ℝ) ≠ 0 := by positivity
    unfold mastDistance at h
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hne] at h
    exact_mod_cast h
  have key : ∀ S : Finset (Finset V), S.sup card = Fintype.card V → univ ∈ S := by
    intro S hS
    have hS' : S.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      rw [sup_empty] at hS
      exact absurd hS (by simp; omega)
    obtain ⟨A, hA, hAS⟩ := exists_mem_eq_sup S hS' card
    rwa [← eq_univ_of_card A (hAS ▸ hS)]
  unfold mastScore at hscore
  have hu := (mem_filter.1 (key _ hscore)).2
  ext A
  rw [← mem_restrictTo_univ_iff h₁, ← mem_restrictTo_univ_iff h₂, hu]

/-- Pairs of `n` elements are at most `n ^ 2`. -/
theorem choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- `s3.2:central`: the quartet trees on whose central path the edge `A | Aᶜ` lies (its sides meet
their taxa in their cherries) number `C(|A|, 2) C(|Aᶜ|, 2)`. -/
theorem card_bipartitionQuartets (A : Finset V) :
    (bipartitionQuartets A).card = A.card.choose 2 * Aᶜ.card.choose 2 := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij (fun s => (A ∩ s.taxa, Aᶜ ∩ s.taxa)) (fun s hs => ?_)
    (fun s hs r hr hsr => ?_) (fun BC hBC => ?_)
  · simp only [bipartitionQuartets, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs
    have h1 := s.sdiff_mem hs
    have hc : s.taxa \ (A ∩ s.taxa) = Aᶜ ∩ s.taxa := by
      ext x
      simp only [mem_sdiff, mem_inter, mem_compl]
      tauto
    rw [hc] at h1
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_left, s.card_of_mem hs⟩, ⟨inter_subset_left, s.card_of_mem h1⟩⟩
  · simp only [bipartitionQuartets, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs hr
    simp only [Prod.mk.injEq] at hsr
    have ht : s.taxa = r.taxa := by
      ext x
      have h1 := congrArg (x ∈ ·) hsr.1
      have h2 := congrArg (x ∈ ·) hsr.2
      simp only [mem_inter, mem_compl, eq_iff_iff] at h1 h2
      by_cases hx : x ∈ A <;> simp_all
    exact QuartetTree.eq_of_taxa_eq_of_mem ht hs (hsr.1 ▸ hr)
  · obtain ⟨B, C⟩ := BC
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hBC
    obtain ⟨⟨hBA, hB⟩, hCA, hC⟩ := hBC
    have hd : Disjoint B C :=
      disjoint_of_subset_left hBA (disjoint_of_subset_right hCA disjoint_compl_right)
    have h4 : (B ∪ C).card = 4 := by rw [card_union_of_disjoint hd, hB, hC]
    have hCA' : ∀ x ∈ C, x ∉ A := fun x hx => mem_compl.1 (hCA hx)
    have hAB : A ∩ (B ∪ C) = B := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx, hx' | hx'⟩
        · exact hx'
        · exact absurd hx (hCA' x hx')
      · intro hx
        exact ⟨hBA hx, Or.inl hx⟩
    have hAC : Aᶜ ∩ (B ∪ C) = C := by
      ext x
      simp only [mem_inter, mem_union, mem_compl]
      constructor
      · rintro ⟨hx, hx' | hx'⟩
        · exact absurd (hBA hx') hx
        · exact hx'
      · intro hx
        exact ⟨hCA' x hx, Or.inr hx⟩
    refine ⟨quartetOfCherry (B ∪ C) B h4 subset_union_left hB, ?_, ?_⟩
    · simp only [bipartitionQuartets, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        quartetOfCherry_taxa, quartetOfCherry_val, hAB]
      simp
    · simp only [quartetOfCherry_taxa, hAB, hAC]

/-- `s3.2:central`: a pendant edge is on no central path; an edge with two taxa on one side is on
`C(n - 2, 2) ≤ n²` of them, and every edge on at most `n⁴`. -/
theorem card_bipartitionQuartets_bounds (A : Finset V) :
    (A.card = 1 → (bipartitionQuartets A).card = 0) ∧
      (A.card = 2 → (bipartitionQuartets A).card = (Fintype.card V - 2).choose 2 ∧
        (bipartitionQuartets A).card ≤ Fintype.card V ^ 2) ∧
      (bipartitionQuartets A).card ≤ Fintype.card V ^ 4 := by
  rw [card_bipartitionQuartets, card_compl]
  refine ⟨fun h => by simp [h], fun h => ⟨by simp [h], ?_⟩, ?_⟩
  · rw [h, Nat.choose_self, one_mul]
    calc (Fintype.card V - 2).choose 2 ≤ (Fintype.card V - 2) ^ 2 := choose_two_le_sq _
      _ ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  · calc A.card.choose 2 * (Fintype.card V - A.card).choose 2
        ≤ A.card ^ 2 * (Fintype.card V - A.card) ^ 2 :=
          Nat.mul_le_mul (choose_two_le_sq _) (choose_two_le_sq _)
      _ ≤ Fintype.card V ^ 2 * Fintype.card V ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_univ A) 2)
            (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
      _ = Fintype.card V ^ 4 := by ring

end Qmc
