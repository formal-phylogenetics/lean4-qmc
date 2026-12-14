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
(`Covers`). Observation 4 needs it; where `ρ*` is defined it holds (`covers_of_not_hasPerfectCut`).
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
  rw [dite_eq_left ⟨⟨S, hS.1⟩, hnp⟩]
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
theorem observation2 {α : ℝ} (_hα : 0 < α) {S' : Finset V} (hS' : 0 < bad Q S')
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

/-- A nonempty cut needs two taxa or more. -/
theorem two_le_card_of_isNonemptyCut {S : Finset V} (hS : IsNonemptyCut S) :
    2 ≤ Fintype.card V := by
  have h1 := card_pos.2 hS.1
  have h2 := card_pos.2 hS.2
  have := card_compl S
  have := card_le_univ S
  omega

/-- On two taxa or more, the cut of a single taxon is nonempty. -/
theorem isNonemptyCut_singleton (h2 : 2 ≤ Fintype.card V) (v : V) : IsNonemptyCut ({v} : Finset V) :=
  ⟨singleton_nonempty v, card_pos.1 (by rw [card_compl, card_singleton]; omega)⟩

omit [Fintype V] in
/-- The cut of the taxon `v` defers the quartet trees with `v` and leaves the others unaffected:
it satisfies and violates none. -/
theorem singleton_cases (v : V) (q : QuartetTree V) :
    ¬ Satisfies {v} q ∧ ¬ Violates {v} q ∧ (Defers {v} q ↔ v ∈ q.taxa) := by
  have hle : ({v} ∩ q.taxa).card ≤ 1 := by
    rw [← card_singleton v]
    exact card_le_card inter_subset_left
  refine ⟨fun h => ?_, fun h => by unfold Violates at h; omega, ?_⟩
  · have := q.card_of_mem h
    omega
  · unfold Defers
    by_cases hv : v ∈ q.taxa
    · rw [singleton_inter_of_mem hv, card_singleton]
      simp [hv]
    · rw [singleton_inter_of_notMem hv, card_empty]
      simp [hv]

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
  -- `C` has a bad edge, so `Q` has a quartet tree, and four taxa or more.
  have hbC : 0 < bad Q C := pos_bad_of_not_hasPerfectCut hnp hC
  have hQ : Q.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    simp [bad] at hbC
  obtain ⟨q, -⟩ := hQ
  have h4 : 4 ≤ Fintype.card V := q.card_taxa ▸ card_le_univ _
  -- The other nonempty cuts, and the largest of their ratios.
  set others := univ.filter fun S : Finset V => IsNonemptyCut S ∧ S ≠ C ∧ S ≠ Cᶜ with hothers
  have hne : others.Nonempty := by
    by_contra hemp
    -- Every singleton cut would be `C` or `Cᶜ`: at most two taxa.
    have hall : ∀ v : V, ({v} : Finset V) ∈ ({C, Cᶜ} : Finset (Finset V)) := by
      intro v
      by_contra hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      exact hemp ⟨{v}, mem_filter.2 ⟨mem_univ _, isNonemptyCut_singleton (by omega) v, hv⟩⟩
    have := card_le_card_of_injOn (s := (univ : Finset V)) (fun v : V => ({v} : Finset V))
      (fun v _ => hall v) (fun v _ w _ h => singleton_injective h)
    have h2 := card_le_two (a := C) (b := Cᶜ)
    rw [card_univ] at this
    omega
  set α₀ := max 0 (others.sup' hne (edgeRatio Q)) with hα₀
  have hlt : others.sup' hne (edgeRatio Q) < edgeRatio Q C := by
    rw [sup'_lt_iff]
    intro S hS
    obtain ⟨hS1, hS2, hS3⟩ := (mem_filter.1 hS).2
    exact huniq S hS1 hS2 hS3
  have hpos : 0 < edgeRatio Q C := by
    obtain ⟨S, hS⟩ := hne
    have : 0 ≤ edgeRatio Q S := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have := le_sup' (edgeRatio Q) hS
    linarith
  refine ⟨α₀, max_lt hpos hlt, fun α hα hαC S hS => ?_⟩
  have hα0 : 0 < α := lt_of_le_of_lt (le_max_left _ _) hα
  -- By Observation 2 the maximum cut weighs more than the empty cut, so it is nonempty.
  have hw := observation2 hα0 hbC hαC hS
  rw [cutWeight_empty] at hw
  have hSne : IsNonemptyCut S := by
    refine ⟨ne_empty_iff_nonempty.1 fun h => ?_, ne_empty_iff_nonempty.1 fun h => ?_⟩
    · rw [h, cutWeight_empty] at hw
      exact lt_irrefl _ hw
    · rw [compl_eq_empty_iff] at h
      rw [h, cutWeight, compl_univ] at hw
      simp at hw
  -- Every other nonempty cut has ratio below `α`, so it weighs less than the empty cut
  -- (Observation 3).
  by_contra hSC
  rw [not_or] at hSC
  have hSo : S ∈ others := mem_filter.2 ⟨mem_univ _, hSne, hSC.1, hSC.2⟩
  have hρ : edgeRatio Q S < α :=
    lt_of_le_of_lt ((le_sup' (edgeRatio Q) hSo).trans (le_max_right _ _)) hα
  have h3 := observation3 (pos_bad_of_not_hasPerfectCut hnp hSne) hρ
  rw [cutWeight_empty] at h3
  linarith

/-! ### Definition 2, Observation 4, Corollary 2 -/

/-- Every taxon is a taxon of a quartet tree of `Q`: `Q` is a set of quartets over the taxa `V`, the
vertices of `G(Q)` (`def:GQ`). -/
def Covers (Q : Finset (QuartetTree V)) : Prop := ∀ v : V, ∃ q ∈ Q, v ∈ q.taxa

/-- **Observation 4** (`obs:4`). Let `G = G(Q)`. Then, for any singleton cut `C_s` in `G`,
`ρ(C_s) = 2`. (The cut has a bad edge, so that `ρ` is defined.) -/
theorem observation4 (hcov : Covers Q) {S : Finset V} (hS : IsSingletonCut S) :
    0 < bad Q S ∧ edgeRatio Q S = 2 := by
  -- The only quartet trees affected by the cut of `v` are those with `v`, each deferred: it adds
  -- two good edges and one bad edge (Observation 1).
  have key : ∀ v : V, 0 < bad Q {v} ∧ good Q {v} = 2 * bad Q {v} := by
    intro v
    have hsat : Q.filter (Satisfies {v}) = ∅ :=
      filter_eq_empty_iff.2 fun q _ => (singleton_cases v q).1
    have hvio : Q.filter (Violates {v}) = ∅ :=
      filter_eq_empty_iff.2 fun q _ => (singleton_cases v q).2.1
    have hdef : Q.filter (Defers {v}) = Q.filter fun q => v ∈ q.taxa :=
      filter_congr fun q _ => (singleton_cases v q).2.2
    rw [good_eq, bad_eq, hsat, hvio, hdef, card_empty]
    obtain ⟨q, hq, hvq⟩ := hcov v
    have : 0 < (Q.filter fun q => v ∈ q.taxa).card := card_pos.2 ⟨q, mem_filter.2 ⟨hq, hvq⟩⟩
    constructor <;> omega
  have hratio : ∀ v : V, edgeRatio Q {v} = 2 := by
    intro v
    unfold edgeRatio
    rw [(key v).2]
    have : (bad Q {v} : ℝ) ≠ 0 := by exact_mod_cast (key v).1.ne'
    push_cast
    rw [mul_div_assoc, div_self this, mul_one]
  obtain ⟨v, rfl | rfl⟩ := hS
  · exact ⟨(key v).1, hratio v⟩
  · refine ⟨by rw [bad_compl]; exact (key v).1, ?_⟩
    unfold edgeRatio
    rw [good_compl, bad_compl]
    exact hratio v

/-- `cor:2:count`, in the proof of Corollary 2: "a graph with `n = 2` contains one singleton cut and
for `n > 2` there are exactly `n` singleton cuts", a cut being the unordered pair of its parts. -/
theorem card_singletonCuts (h2 : 2 ≤ Fintype.card V) :
    (univ.image fun v : V => ({{v}, {v}ᶜ} : Finset (Finset V))).card =
      if Fintype.card V = 2 then 1 else Fintype.card V := by
  split_ifs with hc
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    rw [card_eq_one]
    refine ⟨{{v₀}, {v₀}ᶜ}, ?_⟩
    ext X
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v = v₀
      · rw [hv]
      · -- On two taxa, the complement of one is the other.
        have h1 : ({v}ᶜ : Finset V) = {v₀} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_compl.2 (by simpa using Ne.symm hv)))
            (by rw [card_compl, card_singleton, card_singleton]; omega)).symm
        have h2 : ({v₀}ᶜ : Finset V) = {v} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_compl.2 (by simpa using hv)))
            (by rw [card_compl, card_singleton, card_singleton]; omega)).symm
        rw [h1, h2, pair_comm]
    · rintro rfl
      exact ⟨v₀, rfl⟩
  · rw [card_image_of_injective _ ?_, card_univ]
    intro v w h
    have hmem : ({v} : Finset V) ∈ ({{w}, {w}ᶜ} : Finset (Finset V)) := by
      rw [show ({{w}, {w}ᶜ} : Finset (Finset V)) = {{v}, {v}ᶜ} from h.symm]
      exact mem_insert_self _ _
    rcases mem_insert.1 hmem with h' | h'
    · exact singleton_injective h'
    · have := congrArg card (mem_singleton.1 h')
      rw [card_singleton, card_compl, card_singleton] at this
      omega

/-- Without a perfect cut, and with a nonempty cut, every taxon is a taxon of a quartet tree of `Q`:
the singleton cut of a taxon in no quartet tree would be perfect. -/
theorem covers_of_not_hasPerfectCut (hnp : ¬ HasPerfectCut Q) {S : Finset V}
    (hS : IsNonemptyCut S) : Covers Q := by
  intro v
  have hv : IsNonemptyCut ({v} : Finset V) := by
    refine ⟨singleton_nonempty v, ?_⟩
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hS
    by_cases hxv : x = v
    · refine ⟨y, mem_compl.2 fun hyv => (mem_compl.1 hy) ?_⟩
      rw [mem_singleton.1 hyv, ← hxv]
      exact hx
    · exact ⟨x, mem_compl.2 fun h => hxv (mem_singleton.1 h)⟩
  obtain ⟨q, hq, hpos⟩ :=
    exists_ne_zero_of_sum_ne_zero (pos_bad_of_not_hasPerfectCut hnp hv).ne'
  unfold badIn at hpos
  obtain ⟨⟨x, y⟩, hp⟩ := card_ne_zero.1 hpos
  simp only [mem_filter, mem_product, mem_singleton] at hp
  obtain ⟨⟨rfl, -⟩, hxy⟩ := hp
  refine ⟨q, hq, ?_⟩
  unfold QuartetTree.taxa
  exact mem_sup.2 ⟨{x, y}, hxy, mem_insert_self _ _⟩

/-- **Corollary 2** (`cor:2`). `ρ* ≥ 2` (where `ρ*` is defined). -/
theorem corollary2 {r : ℝ} (hr : ratioStar Q = some r) : 2 ≤ r := by
  obtain ⟨C, hC, rfl⟩ := exists_isRatioOptimal_of_ratioStar hr
  have h2 := two_le_card_of_isNonemptyCut hC.1
  -- `ρ*` is defined: there is no perfect cut, so every taxon is in a quartet tree.
  have hnp : ¬ HasPerfectCut Q := by
    unfold ratioStar at hr
    split_ifs at hr with h
    exact h.2
  have hcov : Covers Q := covers_of_not_hasPerfectCut hnp hC.1
  -- There are singleton cuts (`card_singletonCuts`), and each has ratio 2 (Observation 4).
  have hne : (univ.image fun v : V => ({{v}, {v}ᶜ} : Finset (Finset V))).Nonempty := by
    rw [← card_pos, card_singletonCuts h2]
    split_ifs <;> omega
  obtain ⟨_, hX⟩ := hne
  obtain ⟨v, -, -⟩ := mem_image.1 hX
  obtain ⟨hb, h2r⟩ := observation4 hcov ⟨v, Or.inl rfl⟩
  rw [← h2r]
  exact hC.2.2 {v} (isNonemptyCut_singleton h2 v) hb

/-! ### Observations 5 and 6 -/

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

/-- A cut contains at most all the good edges of `G(Q)`, `|E_g|` of them (the proof of
Observation 5): its good edges are among them, counted once each way. -/
theorem good_le_goodEdgeCount (Q : Finset (QuartetTree V)) (S : Finset V) :
    (good Q S : ℝ) ≤ goodEdgeCount Q := by
  have hnn : ∀ x y, 0 ≤ goodEdge (qWeight Q) x y := fun x y =>
    sum_nonneg fun q _ => by unfold qWeight; split_ifs <;> norm_num
  have h1 := good_eq_sum_goodEdge Q S
  have h2 := good_eq_sum_goodEdge Q Sᶜ
  rw [good_compl, compl_compl] at h2
  have hsplit : ∑ x, ∑ y, goodEdge (qWeight Q) x y =
      ∑ x ∈ S, ∑ y, goodEdge (qWeight Q) x y + ∑ x ∈ Sᶜ, ∑ y, goodEdge (qWeight Q) x y :=
    (sum_add_sum_compl S _).symm
  have hA : ∑ x ∈ S, ∑ y ∈ Sᶜ, goodEdge (qWeight Q) x y ≤
      ∑ x ∈ S, ∑ y, goodEdge (qWeight Q) x y :=
    sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hnn x y
  have hB : ∑ x ∈ Sᶜ, ∑ y ∈ S, goodEdge (qWeight Q) x y ≤
      ∑ x ∈ Sᶜ, ∑ y, goodEdge (qWeight Q) x y :=
    sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hnn x y
  unfold goodEdgeCount
  rw [hsplit]
  linarith

/-- A cut contains at most `|E_g| = 4|Q|` good edges. -/
theorem good_le (Q : Finset (QuartetTree V)) (S : Finset V) : good Q S ≤ 4 * Q.card := by
  have := good_le_goodEdgeCount Q S
  rw [goodEdgeCount_eq] at this
  exact_mod_cast this

/-- A cut with a bad edge has edge ratio at most `|E_g| = 4|Q|` (the proof of Observation 5). -/
theorem edgeRatio_le_four_mul {S : Finset V} (hS : 0 < bad Q S) :
    edgeRatio Q S ≤ 4 * Q.card :=
  (edgeRatio_le_good hS).trans (by exact_mod_cast good_le Q S)

/-- **Observation 5** (`obs:5`). Let `G = G(Q)` and `E_g` the set of good edges. Then `ρ*` is defined
and is at most `|E_g| = 4|Q|` iff `G` has no perfect cut. The taxa are at least two, so that `G`
has a nonempty cut: with one taxon or none there is no cut, `G` has no perfect cut, and `ρ*` is
undefined. -/
theorem observation5 (h2 : 2 ≤ Fintype.card V) :
    (∃ r, ratioStar Q = some r ∧ r ≤ goodEdgeCount Q) ↔ ¬ HasPerfectCut Q := by
  constructor
  · -- `⇐` in the paper: a perfect cut has no edge ratio, and `ρ*` is undefined.
    rintro ⟨r, hr, -⟩
    unfold ratioStar at hr
    split_ifs at hr with h
    exact h.2
  · -- `⇒`: "There are exactly `4|Q|` good edges in the graph. Since there is no perfect cut, any cut
    -- contains at least a single bad edge and we get `ρ* ≤ 4|Q|`."
    intro hnp
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨r, hr⟩ : ∃ r, ratioStar Q = some r := by
      unfold ratioStar
      rw [dite_eq_left ⟨⟨{v}, isNonemptyCut_singleton h2 v⟩, hnp⟩]
      exact ⟨_, rfl⟩
    obtain ⟨C, hC, rfl⟩ := exists_isRatioOptimal_of_ratioStar hr
    exact ⟨_, hr, by rw [goodEdgeCount_eq]; exact edgeRatio_le_four_mul hC.2.1⟩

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
  rw [dite_eq_right]
  rintro ⟨⟨S, hS⟩, -⟩
  exact hno S hS

/-- **Observation 6** (`obs:6`). If `α > 4|Q|` and a nonempty cut is returned, then `G` has a perfect
cut: the returned cut, a maximum cut for the ratio `α`, is perfect. -/
theorem observation6 {α : ℝ} (hα : 4 * (Q.card : ℝ) < α) {S : Finset V} (hS : IsNonemptyCut S)
    (hmax : IsMaxCut (weights Q α) S) : IsPerfect Q S ∧ HasPerfectCut Q := by
  -- "by Observation 5 there is no cut with `ρ > 4|Q|`, we obtain that the cut returned is a perfect
  -- cut": with a bad edge, the returned cut would have ratio at most `4|Q| < α` (the bound of
  -- Observation 5's proof), so it would weigh less than the empty cut (Observation 3).
  have hper : IsPerfect Q S := by
    by_contra h
    have hb : 0 < bad Q S := Nat.pos_of_ne_zero h
    have h3 := observation3 hb (lt_of_le_of_lt (edgeRatio_le_four_mul hb) hα)
    have := hmax ∅
    linarith
  exact ⟨hper, S, hS, hper⟩

end Qmc
