module

public import Qmc.Graph

/-!
# The edge ratio of a cut (Snir, Rao 2010, Section 2.4)

* **Definition 1** (`edgeRatio`): `ρ(C)`, the number of good edges of the cut over the number of bad
  ones; it is undefined for a perfect cut, and the statements about it assume a bad edge. The cuts
  that maximize it (`IsRatioOptimal`) and the optimal ratio `ρ*` (`ratioStar`), defined when there
  is a nonempty cut and no perfect one (Observation 5).
* **Definition 2**: singleton cuts (`IsSingletonCut`), perfect cuts (`IsPerfect`, `HasPerfectCut`).
* The example that opens the section (`section24_example`).
* **Observations 2-6**, **Corollaries 1-2**.

`Q` is "a set of quartets over the taxa set `X`": every taxon is a taxon of some quartet tree of `Q`
(`Covers`). Observation 4 needs it, and Corollary 2 through it; the other statements hold without it.
-/

@[expose] public noncomputable section

namespace Qmc

open Finset Phylogenetics Phylogenetics.Amalgamation
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}

/-- **Definition 1** (`def:1`): the edge ratio `ρ(C)` of the cut `S`, the number of good edges over
the number of bad edges in it. It is undefined for a perfect cut (no bad edge, Observation 5), where
the formula gives `0`; every statement below assumes a bad edge where it uses `ρ`. -/
def edgeRatio (Q : Finset (QuartetTree V)) (S : Finset V) : ℝ := (good Q S : ℝ) / bad Q S

/-- **Definition 2** (`def:2`): a cut is *perfect* if there are no bad edges in it. -/
def IsPerfect (Q : Finset (QuartetTree V)) (S : Finset V) : Prop := bad Q S = 0

/-- `G(Q)` has a perfect cut: a nonempty cut with no bad edge. -/
def HasPerfectCut (Q : Finset (QuartetTree V)) : Prop := ∃ S, IsNonemptyCut S ∧ IsPerfect Q S

/-- **Definition 2** (`def:2`): the singleton cut `(V ∖ v, {v})` of a taxon `v`, either part named. -/
def IsSingletonCut (S : Finset V) : Prop := ∃ v, S = {v} ∨ S = {v}ᶜ

/-- `C*` (`def:1`): a nonempty cut with a bad edge whose edge ratio is at least that of every
nonempty cut with a bad edge. -/
def IsRatioOptimal (Q : Finset (QuartetTree V)) (S : Finset V) : Prop :=
  IsNonemptyCut S ∧ 0 < bad Q S ∧
    ∀ S', IsNonemptyCut S' → 0 < bad Q S' → edgeRatio Q S' ≤ edgeRatio Q S

/-- `ρ*` (`def:1`), the optimal edge ratio of `G(Q)`: the largest edge ratio of a nonempty cut,
defined (`some`) when `G(Q)` has a nonempty cut and no perfect one (Observation 5). -/
def ratioStar (Q : Finset (QuartetTree V)) : Option ℝ :=
  if h : (∃ S : Finset V, IsNonemptyCut S) ∧ ¬ HasPerfectCut Q then
    some ((univ.filter IsNonemptyCut).sup' (by
      obtain ⟨S, hS⟩ := h.1
      exact ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩⟩) (edgeRatio Q))
  else none

/-- Without a perfect cut, every nonempty cut has a bad edge. -/
theorem pos_bad_of_not_hasPerfectCut (hnp : ¬ HasPerfectCut Q) {S : Finset V}
    (hS : IsNonemptyCut S) : 0 < bad Q S :=
  Nat.pos_of_ne_zero fun h => hnp ⟨S, hS, h⟩

/-- The edge ratio of a cut with a bad edge is at most its number of good edges. -/
theorem edgeRatio_le_good {S : Finset V} (hS : 0 < bad Q S) : edgeRatio Q S ≤ good Q S := by
  unfold edgeRatio
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hS)

/-- `ρ*` is the edge ratio of every cut that maximizes it. -/
theorem ratioStar_eq_of_isRatioOptimal (hnp : ¬ HasPerfectCut Q) {S : Finset V}
    (hS : IsRatioOptimal Q S) : ratioStar Q = some (edgeRatio Q S) := by
  unfold ratioStar
  rw [dif_pos ⟨⟨S, hS.1⟩, hnp⟩]
  congr 1
  apply le_antisymm
  · exact sup'_le _ _ fun S' hS' =>
      hS.2.2 S' (mem_filter.1 hS').2 (pos_bad_of_not_hasPerfectCut hnp (mem_filter.1 hS').2)
  · exact le_sup' (edgeRatio Q) (mem_filter.2 ⟨mem_univ _, hS.1⟩)

/-- When `ρ*` is defined, a cut attains it. -/
theorem exists_isRatioOptimal_of_ratioStar {r : ℝ} (h : ratioStar Q = some r) :
    ∃ S, IsRatioOptimal Q S ∧ edgeRatio Q S = r := by
  unfold ratioStar at h
  split_ifs at h with hc
  obtain ⟨S, hS, hSr⟩ := exists_mem_eq_sup' (s := univ.filter IsNonemptyCut) (by
    obtain ⟨S, hS⟩ := hc.1
    exact ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩⟩) (edgeRatio Q)
  have hr : r = edgeRatio Q S := (Option.some_inj.1 h).symm.trans hSr
  refine ⟨S, ⟨(mem_filter.1 hS).2, pos_bad_of_not_hasPerfectCut hc.2 (mem_filter.1 hS).2,
    fun S' hS' _ => ?_⟩, hr.symm⟩
  rw [← hSr]
  exact le_sup' (edgeRatio Q) (mem_filter.2 ⟨mem_univ _, hS'⟩)

/-- `s2.4:independent`: `C*` and `ρ*` are a combinatorial property of `G` independent of any edge
weight function (their definitions mention only the edges of `G(Q)`). -/
theorem ratioStar_eq_of_good_bad {Q Q' : Finset (QuartetTree V)}
    (hg : ∀ S, good Q S = good Q' S) (hb : ∀ S, bad Q S = bad Q' S) :
    ratioStar Q = ratioStar Q' := by
  have hr : edgeRatio Q = edgeRatio Q' := funext fun S => by unfold edgeRatio; rw [hg, hb]
  have hp : HasPerfectCut Q ↔ HasPerfectCut Q' := by
    unfold HasPerfectCut IsPerfect
    simp only [hb]
  unfold ratioStar
  simp only [hp, hr]

/-! ### The example of Section 2.4 -/

/-- `s2.4:example`. "Consider a graph with one cut `C'` with 200 good edges and 10 bad ones, and
another cut `C''` with 30 good edges and a single bad edge. Clearly `C''` is better with
`ρ(C'') = 30 > ρ(C') = 20`. Now, for `α = 10`, we have by (1) `w(C') = 200 - α · 10 = 100` versus
`w(C'') = 30 - α · 1 = 20`. In contrast, for `α = 100`, we have `w(C') = -800` versus `w(C'') = -70`
and both are inferior to `w(C_∅) = 0`. The optimal `α` is `30 - ε` for some small `ε` for which
`w(C'')` is bigger than both `w(C')` and `w(C_∅) = 0`." The weight of a cut with `g` good and `b`
bad edges is `g - α b` (Eq. 1). The paper writes `w(C'') = -800` for `w(C') = -800`, a misprint. -/
theorem section24_example :
    (30 : ℝ) / 1 > 200 / 10 ∧ (200 : ℝ) / 10 = 20 ∧ (30 : ℝ) / 1 = 30 ∧
      (200 : ℝ) - 10 * 10 = 100 ∧ (30 : ℝ) - 10 * 1 = 20 ∧
      (200 : ℝ) - 100 * 10 = -800 ∧ (30 : ℝ) - 100 * 1 = -70 ∧
      (200 : ℝ) - 100 * 10 < 0 ∧ (30 : ℝ) - 100 * 1 < 0 ∧
      ∀ ε : ℝ, 0 < ε → ε < 10 →
        200 - (30 - ε) * 10 < 30 - (30 - ε) * 1 ∧ 0 < 30 - (30 - ε) * 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun ε hε hε10 => ⟨by linarith, by linarith⟩⟩

/-! ### Observations 2 and 3, Corollary 1 -/

/-- The objective of a cut with a bad edge, by the definition of `ρ`:
`w(C') = |E_g ∩ E_C'| - α |E_b ∩ E_C'| = (ρ(C') - α) |E_b ∩ E_C'|` (proof of Observation 2). -/
theorem objective_eq_edgeRatio (α : ℝ) {S : Finset V} (hS : 0 < bad Q S) :
    objective Q α S = (edgeRatio Q S - α) * bad Q S := by
  unfold objective edgeRatio
  have hb : (bad Q S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [sub_mul, div_mul_cancel₀ _ hb]

/-- **Observation 2** (`obs:2`). Let `α > 0` be the weight ratio parameter and assume there is a cut
`C'` with `ρ(C') > α`. Then the maximum cut `C^m` (in the weighted graph `G`) satisfies
`w(C^m) > w(C_∅)`. -/
theorem observation2 {α : ℝ} (hα : 0 < α) {S' : Finset V} (hS' : 0 < bad Q S')
    (hρ : α < edgeRatio Q S') {S : Finset V} (hS : IsMaxCut (weights Q α) S) :
    cutWeight (weights Q α) ∅ < cutWeight (weights Q α) S := by
  -- `w(C') = (ρ(C') - α) |E_b ∩ E_C'| > 0 = w(C_∅)`, and the maximum cut weighs at least `w(C')`.
  have h1 : 0 < cutWeight (weights Q α) S' := by
    rw [cutWeight_weights, objective_eq_edgeRatio α hS']
    exact mul_pos (by linarith) (by exact_mod_cast hS')
  rw [cutWeight_empty]
  exact lt_of_lt_of_le h1 (hS S')

/-- **Observation 3** (`obs:3`). For a cut `C'` with `ρ(C') < α`, `w(C') < w(C_∅)`. -/
theorem observation3 {α : ℝ} {S' : Finset V} (hS' : 0 < bad Q S') (hρ : edgeRatio Q S' < α) :
    cutWeight (weights Q α) S' < cutWeight (weights Q α) ∅ := by
  rw [cutWeight_weights, objective_eq_edgeRatio α hS', cutWeight_empty]
  exact mul_neg_of_neg_of_pos (by linarith) (by exact_mod_cast hS')

/-- **Corollary 1** (`cor:1`). "`C*` (the cut maximizing `ρ`) is the maximum cut obtained by the
maximum `α` s.t. `α < ρ*`." No largest `α < ρ*` exists; the statement is read as: for every `α < ρ*`
close enough to `ρ*`, the maximum cut is `C*`. The proof's "`ρ(C*) > ρ(C')` for every cut
`C' ≠ C*`" makes `C*` the only cut of ratio `ρ*` (`C*` and its complement being one cut), and its
use of `ρ(C')` gives every other cut a bad edge: `G(Q)` has no perfect cut, the condition under
which `ρ*` is defined (Observation 5). -/
theorem corollary1 (hnp : ¬ HasPerfectCut Q) {C : Finset V} (hC : IsNonemptyCut C)
    (huniq : ∀ S, IsNonemptyCut S → S ≠ C → S ≠ Cᶜ → edgeRatio Q S < edgeRatio Q C) :
    ∃ α₀ < edgeRatio Q C, ∀ α, α₀ < α → α < edgeRatio Q C →
      ∀ S, IsMaxCut (weights Q α) S → S = C ∨ S = Cᶜ := by
  sorry

/-! ### Definition 2, Observation 4, Corollary 2 -/

/-- Every taxon is a taxon of a quartet tree of `Q`: `Q` is a set of quartets over the taxa `V`, the
vertices of `G(Q)` (`def:GQ`). -/
def Covers (Q : Finset (QuartetTree V)) : Prop := ∀ v : V, ∃ q ∈ Q, v ∈ q.taxa

/-- **Observation 4** (`obs:4`). Let `G = G(Q)`. Then, for any singleton cut `C_s` in `G`,
`ρ(C_s) = 2`. (The cut has a bad edge, so that `ρ` is defined.) -/
theorem observation4 (hcov : Covers Q) {S : Finset V} (hS : IsSingletonCut S) :
    0 < bad Q S ∧ edgeRatio Q S = 2 := by
  sorry

/-- `cor:2:count`, in the proof of Corollary 2: "a graph with `n = 2` contains one singleton cut and
for `n > 2` there are exactly `n` singleton cuts", a cut being the unordered pair of its parts. -/
theorem card_singletonCuts (h2 : 2 ≤ Fintype.card V) :
    (univ.image fun v : V => ({{v}, {v}ᶜ} : Finset (Finset V))).card =
      if Fintype.card V = 2 then 1 else Fintype.card V := by
  sorry

/-- **Corollary 2** (`cor:2`). `ρ* ≥ 2` (where `ρ*` is defined). -/
theorem corollary2 (hcov : Covers Q) {r : ℝ} (hr : ratioStar Q = some r) : 2 ≤ r := by
  sorry

/-! ### Observations 5 and 6 -/

/-- A quartet tree puts at most four good edges in a cut. -/
theorem goodIn_le (q : QuartetTree V) (S : Finset V) : goodIn q S ≤ 4 := by
  obtain ⟨-, h1, h2, -, h4, -, -⟩ := cases_quartetTree S q
  rw [goodIn_eq_ite]
  split_ifs <;> first | omega | (exfalso; tauto)

/-- The good edges of `G(Q)` between two sets of taxa, quartet tree by quartet tree. -/
theorem sum_goodEdge_eq (Q : Finset (QuartetTree V)) (A B : Finset V) :
    (∑ q ∈ Q, (((A ×ˢ B).filter fun p => Separated q p.1 p.2).card : ℝ)) =
      ∑ x ∈ A, ∑ y ∈ B, goodEdge (qWeight Q) x y := by
  unfold goodEdge qWeight
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]
  have h : ∀ x y, (∑ q : QuartetTree V, if Separated q x y then (if q ∈ Q then (1 : ℝ) else 0)
      else 0) = ∑ q ∈ Q, if Separated q x y then (1 : ℝ) else 0 := by
    intro x y
    rw [show (∑ q : QuartetTree V, if Separated q x y then (if q ∈ Q then (1 : ℝ) else 0) else 0) =
        ∑ q : QuartetTree V, if q ∈ Q then (if Separated q x y then (1 : ℝ) else 0) else 0 from
      sum_congr rfl fun q _ => by split_ifs <;> rfl]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- A quartet tree has eight ordered pairs of separated taxa: its four good edges, both ways. -/
theorem card_separated (q : QuartetTree V) :
    ((univ ×ˢ univ).filter fun p : V × V => Separated q p.1 p.2).card = 8 := by
  obtain ⟨B, C, hq, hB, hC, hBC, -⟩ := q.exists_eq_pair
  have hset : ((univ ×ˢ univ).filter fun p : V × V => Separated q p.1 p.2) = (B ×ˢ C) ∪ (C ×ˢ B) := by
    ext ⟨x, y⟩
    simp [separated_iff_of_val hq hBC]
  have hdis : Disjoint (B ×ˢ C) (C ×ˢ B) := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_product] at h1 h2
    exact disjoint_left.1 hBC h1.1 h2.1
  rw [hset, card_union_of_disjoint hdis, card_product, card_product, hB, hC]

/-- The number of good edges of `G(Q)`, `|E_g|`: each edge `(x, y)` is counted once. -/
def goodEdgeCount (Q : Finset (QuartetTree V)) : ℝ := (∑ x, ∑ y, goodEdge (qWeight Q) x y) / 2

/-- `obs:5`: "There are exactly `4|Q|` good edges in the graph." -/
theorem goodEdgeCount_eq (Q : Finset (QuartetTree V)) : goodEdgeCount Q = 4 * Q.card := by
  unfold goodEdgeCount
  rw [← sum_goodEdge_eq]
  simp only [card_separated]
  rw [sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- A cut contains at most all the good edges. -/
theorem good_le (Q : Finset (QuartetTree V)) (S : Finset V) : good Q S ≤ 4 * Q.card := by
  calc good Q S = ∑ q ∈ Q, goodIn q S := rfl
    _ ≤ ∑ _q ∈ Q, 4 := sum_le_sum fun q _ => goodIn_le q S
    _ = 4 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Observation 5** (`obs:5`). Let `G = G(Q)` and `E_g` the set of good edges. Then `ρ*` is defined
and is at most `|E_g| = 4|Q|` iff `G` has no perfect cut. The taxa are at least two, so that `G`
has a nonempty cut: with one taxon or none there is no cut, `G` has no perfect cut, and `ρ*` is
undefined. -/
theorem observation5 (h2 : 2 ≤ Fintype.card V) :
    (∃ r, ratioStar Q = some r ∧ r ≤ goodEdgeCount Q) ↔ ¬ HasPerfectCut Q := by
  sorry

/-- `obs:5` fails with fewer than two taxa: there is no cut, hence no perfect cut, and `ρ*` is
undefined. -/
theorem observation5_card_le_one (h1 : Fintype.card V ≤ 1) :
    ¬ HasPerfectCut Q ∧ ratioStar Q = none := by
  have hno : ∀ S : Finset V, ¬ IsNonemptyCut S := by
    rintro S ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have : x = y := Fintype.card_le_one_iff.1 h1 x y
    exact (mem_compl.1 hy) (this ▸ hx)
  refine ⟨fun ⟨S, hS, _⟩ => hno S hS, ?_⟩
  unfold ratioStar
  rw [dif_neg]
  rintro ⟨⟨S, hS⟩, -⟩
  exact hno S hS

/-- **Observation 6** (`obs:6`). If `α > 4|Q|` and a nonempty cut is returned, then `G` has a perfect
cut: the returned cut, a maximum cut for the ratio `α`, is perfect. -/
theorem observation6 {α : ℝ} (hα : 4 * (Q.card : ℝ) < α) {S : Finset V} (hS : IsNonemptyCut S)
    (hmax : IsMaxCut (weights Q α) S) : IsPerfect Q S ∧ HasPerfectCut Q := by
  sorry

end Qmc
