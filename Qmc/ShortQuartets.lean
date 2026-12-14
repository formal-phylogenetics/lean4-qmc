module

public import Qmc.Examples

/-!
# Short quartets and the example of Fig. 10 (Snir, Rao 2010, Section 2.6)

A quartet tree `ab|cd` *defines* the edge `e = (u, v)` of a binary tree when, upon removal of `u` and
`v`, each of `a, b, c, d` is in a different one of the four subtrees; each subtree is rooted at the
internal node neighbouring `u` or `v`, and the quartet tree is *short for* `e` when each of its taxa
is closest to the root of its subtree. On a tree given by the sides of its splits, the edge is a side
`A` (with `Aᶜ`); the four subtrees are the largest sides strictly inside `A` and inside `Aᶜ`
(`Phylogenetics.childClusters`); and the edges between the root of the subtree `B` and the leaf
`x ∈ B` are the sides strictly inside `B` that contain `x`, which `depthIn` counts.

The example of Fig. 10 is the tree of Fig. 6a, the caterpillar `12|3|4|56`, with the quartet trees
12|34, 23|45 and 34|56, one short quartet for each internal edge. The section claims:

* the tree "gives rise to" these three short quartets: they are short (`fig10_short`); the middle edge
  has four, as its subtrees `{1,2}` and `{5,6}` have two closest taxa each (`fig10_short_middle`);
* "every edge in the tree satisfies one quartet and defers another" (`fig10_edges`): every split of
  the tree satisfies exactly one of them and defers another; the middle one defers two;
* "the cut `{{1,2,5,6},{3,4}}` gives a gain of `2ε` versus `ε` by any real split of the tree": it
  satisfies two of the quartet trees, each split of the tree one; it also violates 23|45
  (`fig10_gain`);
* "A MaxCut will put {3,4} in one part and {1,2,5,6} in another as it yields a better cut than any
  cut induced by a tree edge": true for the weights of every `α` with `0 < α < 4`
  (`fig10_maxCut`), not for the edge ratio;
* "a naive application of the Parametric MaxCut algorithm will return the erroneous splits": false
  for Fig. 10 at a fine precision. The edge ratio is largest, `6`, at the splits `{1,2}` and `{5,6}`
  of the tree; the cut `{3,4} | {1,2,5,6}` has `5`; and Parametric MaxCut with an exact MaxCut and
  `0 < ε < 1` returns a split of the tree (`fig10_pmc`). At a coarse precision, `ε ≥ 2`, an exact
  MaxCut that breaks the ties at `α = 4` and `α = 6` against the tree makes it return
  `{3,4} | {1,2,5,6}` (`fig10_pmc_coarse`).
-/

@[expose] public noncomputable section

namespace Qmc.Examples

open Finset Phylogenetics Phylogenetics.Amalgamation
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges between the root of the subtree `B` of `T` and its taxon `x`: the sides of
`T` strictly inside `B` that contain `x` (`def:short`). -/
def depthIn (T : Finset (Finset V)) (B : Finset V) (x : V) : ℕ :=
  (T.filter fun C => x ∈ C ∧ C ⊂ B).card

/-- The four subtrees around the edge `A | Aᶜ` of `T`: the largest sides strictly inside `A`, and
inside `Aᶜ`. -/
def subtreesAt (T : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  childClusters T A ∪ childClusters T Aᶜ

/-- `def:short`: the quartet tree `q` *defines* the edge `A | Aᶜ` of `T`: it is the quartet tree the
edge induces (`A` meets its taxa in a cherry), and each of its taxa is in a different subtree around
the edge. -/
def DefinesEdge (T : Finset (Finset V)) (A : Finset V) (q : QuartetTree V) : Prop :=
  A ∩ q.taxa ∈ q.val ∧ ∀ B ∈ subtreesAt T A, (B ∩ q.taxa).card = 1

/-- `def:short`: the quartet tree `q` is *short for* the edge `A | Aᶜ` of `T`: it defines the edge,
and each of its taxa is closest to the root of its subtree. -/
def IsShortFor (T : Finset (Finset V)) (A : Finset V) (q : QuartetTree V) : Prop :=
  DefinesEdge T A q ∧ ∀ B ∈ subtreesAt T A, ∀ x ∈ B ∩ q.taxa, ∀ y ∈ B, depthIn T B x ≤ depthIn T B y

/-- The quartet trees of Fig. 10b: 12|34, 23|45 and 34|56. -/
def q10 : Finset (QuartetTree (Fin 6)) :=
  {quartetTree 0 1 2 3 (by decide), quartetTree 1 2 3 4 (by decide),
    quartetTree 2 3 4 5 (by decide)}

omit [Fintype V] in
/-- The quartet trees of `Q` that the partition `(A, Aᶜ)` satisfies, by a computable test. -/
theorem filter_satisfies (Q : Finset (QuartetTree V)) (A : Finset V) :
    Q.filter (Satisfies A) = Q.filter fun q => A ∩ q.taxa ∈ q.val :=
  filter_congr fun _ _ => Iff.rfl

omit [Fintype V] in
/-- The quartet trees of `Q` that the partition `(A, Aᶜ)` defers, by a computable test. -/
theorem filter_defers (Q : Finset (QuartetTree V)) (A : Finset V) :
    Q.filter (Defers A) =
      Q.filter fun q => (A ∩ q.taxa).card = 1 ∨ (A ∩ q.taxa).card = 3 :=
  filter_congr fun _ _ => Iff.rfl

/-- The cuts of `G(Q)` for the quartet trees of Fig. 10b: with `g` good and `b` bad edges, `g ≤ 10`,
`g ≤ 2 + 4b` and `g ≤ 6b`; ten good and two bad edges only for `{3,4} | {1,2,5,6}`; a bad edge in
every nonempty cut; and a ratio above `5` only for the internal splits of the tree. -/
theorem cuts_q10 (S : Finset (Fin 6)) :
    good q10 S ≤ 10 ∧ good q10 S ≤ 2 + 4 * bad q10 S ∧ good q10 S ≤ 6 * bad q10 S ∧
      (good q10 S = 10 → bad q10 S = 2 → S = {2, 3} ∨ S = {2, 3}ᶜ) ∧
      (IsNonemptyCut S → 0 < bad q10 S) ∧
      (IsNonemptyCut S → 5 * bad q10 S < good q10 S → S ∈ internalSides tree6a) := by
  revert S
  simp only [q10, IsNonemptyCut]
  simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
  set_option synthInstance.maxSize 4000 in decide +kernel

/-- The edges of the cuts `{1,2}`, `{5,6}` and `{3,4}` of `G(Q)` for the quartet trees of Fig. 10b,
and of the internal splits of the tree. -/
theorem edges_q10 :
    good q10 {0, 1} = 6 ∧ bad q10 {0, 1} = 1 ∧ good q10 {4, 5} = 6 ∧ bad q10 {4, 5} = 1 ∧
      good q10 {2, 3} = 10 ∧ bad q10 {2, 3} = 2 ∧
      ∀ A ∈ internalSides tree6a,
        (good q10 A = 6 ∧ bad q10 A = 1) ∨ (good q10 A = 8 ∧ bad q10 A = 2) := by
  simp only [q10]
  simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
  set_option synthInstance.maxSize 4000 in decide +kernel

/-- For `0 ≤ α ≤ 4`, the cut `{3,4} | {1,2,5,6}` is a maximum cut of `G(Q)` for the quartet trees of
Fig. 10b. -/
theorem isMaxCut_q10 {α : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4) : IsMaxCut (weights q10 α) {2, 3} := by
  obtain ⟨-, -, -, -, g23, b23, -⟩ := edges_q10
  intro S
  obtain ⟨f1, f2, -⟩ := cuts_q10 S
  rw [cutWeight_weights_eq, cutWeight_weights_eq, g23, b23]
  have f1' : (good q10 S : ℝ) ≤ 10 := by exact_mod_cast f1
  have f2' : (good q10 S : ℝ) ≤ 2 + 4 * bad q10 S := by exact_mod_cast f2
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 f1') (sub_nonneg.2 hα4), mul_nonneg (sub_nonneg.2 f2') hα]

/-- `fig:10:short`: the three quartet trees of Fig. 10b are short for the edges `{1,2} | {3,4,5,6}`,
`{1,2,3} | {4,5,6}` and `{1,2,3,4} | {5,6}` of the tree of Fig. 10a. -/
theorem fig10_short :
    IsShortFor tree6a {0, 1} (quartetTree 0 1 2 3 (by decide)) ∧
      IsShortFor tree6a {0, 1, 2} (quartetTree 1 2 3 4 (by decide)) ∧
      IsShortFor tree6a {0, 1, 2, 3} (quartetTree 2 3 4 5 (by decide)) := by
  unfold IsShortFor DefinesEdge
  set_option synthInstance.maxSize 4000 in decide +kernel

/-- `fig:10:short`, against "(b) the three short quartets it induces": the middle edge
`{1,2,3} | {4,5,6}` has four short quartets, 13|45, 13|46, 23|45 and 23|46, since the subtrees
`{1,2}` and `{5,6}` have two closest taxa each. -/
theorem fig10_short_middle :
    univ.filter (IsShortFor tree6a {0, 1, 2}) =
      {quartetTree 0 2 3 4 (by decide), quartetTree 0 2 3 5 (by decide),
        quartetTree 1 2 3 4 (by decide), quartetTree 1 2 3 5 (by decide)} := by
  ext q
  obtain ⟨B, C, hq, hB, hC, hBC, ht⟩ := q.exists_eq_pair
  -- Both sides depend only on the cherries `B` and `C` of `q`: check every pair of cherries.
  have key : ∀ B ∈ powersetCard 2 (univ : Finset (Fin 6)),
      ∀ C ∈ powersetCard 2 (univ : Finset (Fin 6)), Disjoint B C →
      (((({0, 1, 2} : Finset (Fin 6)) ∩ (B ∪ C) ∈ ({B, C} : Finset (Finset (Fin 6))) ∧
          ∀ D ∈ subtreesAt tree6a {0, 1, 2}, (D ∩ (B ∪ C)).card = 1) ∧
        ∀ D ∈ subtreesAt tree6a {0, 1, 2}, ∀ x ∈ D ∩ (B ∪ C), ∀ y ∈ D,
          depthIn tree6a D x ≤ depthIn tree6a D y) ↔
        ({B, C} : Finset (Finset (Fin 6))) = {{0, 2}, {3, 4}} ∨
          ({B, C} : Finset (Finset (Fin 6))) = {{0, 2}, {3, 5}} ∨
          ({B, C} : Finset (Finset (Fin 6))) = {{1, 2}, {3, 4}} ∨
          ({B, C} : Finset (Finset (Fin 6))) = {{1, 2}, {3, 5}}) := by
    set_option synthInstance.maxSize 4000 in decide +kernel
  simp only [mem_filter, mem_univ, true_and]
  unfold IsShortFor DefinesEdge
  rw [ht, hq, key B (mem_powersetCard.2 ⟨subset_univ _, hB⟩) C
    (mem_powersetCard.2 ⟨subset_univ _, hC⟩) hBC]
  simp only [mem_insert, mem_singleton, Subtype.ext_iff, quartetTree_val, hq]

/-- `fig:10:edges`: "every edge in the tree satisfies one quartet and defers another": every internal
split of the tree satisfies exactly one of the three quartet trees and defers another; the middle
split `{1,2,3} | {4,5,6}` defers the other two. -/
theorem fig10_edges :
    (∀ A ∈ internalSides tree6a, (q10.filter (Satisfies A)).card = 1 ∧
      1 ≤ (q10.filter (Defers A)).card) ∧
      (q10.filter (Defers ({0, 1, 2} : Finset (Fin 6)))).card = 2 := by
  simp only [filter_satisfies, filter_defers]
  set_option synthInstance.maxSize 4000 in decide +kernel

/-- `fig:10:gain`: "the cut `{{1,2,5,6},{3,4}}` gives a gain of `2ε` versus `ε` by any real split of
the tree", counting `ε` for each satisfied quartet tree: it satisfies 12|34 and 34|56, and every split
of the tree satisfies one. It also violates 23|45, which the comparison leaves out. -/
theorem fig10_gain :
    (q10.filter (Satisfies ({2, 3} : Finset (Fin 6)))).card = 2 ∧
      Violates {2, 3} (quartetTree 1 2 3 4 (by decide)) ∧
      ∀ A ∈ internalSides tree6a, (q10.filter (Satisfies A)).card = 1 := by
  simp only [filter_satisfies]
  refine ⟨by decide, by unfold Violates; decide, ?_⟩
  set_option synthInstance.maxSize 4000 in decide +kernel

/-- `fig:10:maxcut`: "A MaxCut will put {3,4} in one part and {1,2,5,6} in another as it yields a
better cut than any cut induced by a tree edge": for the weights of every `α` with `0 < α < 4`, the cut
`{3,4} | {1,2,5,6}` is the only maximum cut, and weighs more than every split of the tree. -/
theorem fig10_maxCut {α : ℝ} (hα : 0 < α) (hα4 : α < 4) :
    IsMaxCut (weights q10 α) {2, 3} ∧
      (∀ S, IsMaxCut (weights q10 α) S → S = {2, 3} ∨ S = {2, 3}ᶜ) ∧
      ∀ A ∈ internalSides tree6a, cutWeight (weights q10 α) A < cutWeight (weights q10 α) {2, 3} := by
  obtain ⟨-, -, -, -, g23, b23, hint⟩ := edges_q10
  refine ⟨isMaxCut_q10 hα.le hα4.le, fun S hS => ?_, fun A hA => ?_⟩
  · -- A maximum cut has ten good and two bad edges, which only `{3,4} | {1,2,5,6}` has.
    obtain ⟨f1, f2, -, f3, -⟩ := cuts_q10 S
    have h := hS {2, 3}
    rw [cutWeight_weights_eq, cutWeight_weights_eq, g23, b23] at h
    push_cast at h
    have f1' : (good q10 S : ℝ) ≤ 10 := by exact_mod_cast f1
    have f2' : (good q10 S : ℝ) ≤ 2 + 4 * bad q10 S := by exact_mod_cast f2
    have hg : (good q10 S : ℝ) = 10 := by
      by_contra hne
      have hlt : (good q10 S : ℝ) < 10 := lt_of_le_of_ne f1' hne
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hα4), mul_nonneg (sub_nonneg.2 f2') hα.le]
    have hb : (bad q10 S : ℝ) = 2 := by
      rw [hg] at h f2'
      apply le_antisymm _ (by linarith)
      by_contra hlt
      nlinarith [mul_pos hα (sub_pos.2 (not_le.1 hlt))]
    exact f3 (by exact_mod_cast hg) (by exact_mod_cast hb)
  · rw [cutWeight_weights_eq, cutWeight_weights_eq, g23, b23]
    rcases hint A hA with ⟨hg, hb⟩ | ⟨hg, hb⟩ <;> rw [hg, hb] <;> push_cast <;> linarith

/-- `fig:10:maxcut`, at `α = 4` and beyond: the cut `{3,4} | {1,2,5,6}` is no longer better than the
splits of the tree. -/
theorem fig10_maxCut_four {α : ℝ} (hα : 4 ≤ α) :
    cutWeight (weights q10 α) {2, 3} ≤ cutWeight (weights q10 α) {0, 1} := by
  obtain ⟨g01, b01, -, -, g23, b23, -⟩ := edges_q10
  rw [cutWeight_weights_eq, cutWeight_weights_eq, g23, b23, g01, b01]
  push_cast
  linarith

/-- `s2.6:naive-pmc`, against "a naive application of the Parametric MaxCut algorithm will return the
erroneous splits as illustrated in the figures": on Fig. 10, `ρ* = 6`, attained by the splits
`{1,2}` and `{5,6}` of the tree; the cut `{3,4} | {1,2,5,6}` has ratio 5; and Parametric MaxCut with
an exact MaxCut and `0 < ε < 1` returns a split of the tree (Observation 7). -/
theorem fig10_pmc :
    ratioStar q10 = some 6 ∧ edgeRatio q10 {0, 1} = 6 ∧ edgeRatio q10 {4, 5} = 6 ∧
      edgeRatio q10 {2, 3} = 5 ∧
      ∀ maxCut : (Fin 6 → Fin 6 → ℝ) → Finset (Fin 6),
        (∀ α, 0 < α → IsMaxCut (weights q10 α) (maxCut (weights q10 α))) →
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C, (pmc q10 maxCut ε).1 = some C ∧ C ∈ internalSides tree6a := by
  obtain ⟨g01, b01, g45, b45, g23, b23, -⟩ := edges_q10
  have hnp : ¬ HasPerfectCut q10 := fun ⟨S, hS, hp⟩ => ((cuts_q10 S).2.2.2.2.1 hS).ne' hp
  have h01 : IsNonemptyCut ({0, 1} : Finset (Fin 6)) := by unfold IsNonemptyCut; decide
  have hr01 : edgeRatio q10 {0, 1} = 6 := by
    unfold edgeRatio
    rw [g01, b01]
    norm_num
  have hopt : IsRatioOptimal q10 {0, 1} := ⟨h01, by rw [b01]; norm_num, fun S' _ hb' => by
    rw [hr01]
    unfold edgeRatio
    rw [div_le_iff₀ (by exact_mod_cast hb')]
    exact_mod_cast (cuts_q10 S').2.2.1⟩
  have hrs : ratioStar q10 = some 6 := by rw [ratioStar_eq_of_isRatioOptimal hnp hopt, hr01]
  refine ⟨hrs, hr01, by unfold edgeRatio; rw [g45, b45]; norm_num,
    by unfold edgeRatio; rw [g23, b23]; norm_num, fun maxCut hmc ε hε hε1 => ?_⟩
  -- The cut returned has ratio above `5`: an internal split of the tree.
  obtain ⟨C, hC, hne, hb, hlt⟩ := observation7 maxCut hmc hε hε1 hrs
  refine ⟨C, hC, (cuts_q10 C).2.2.2.2.2 hne ?_⟩
  have h5 : 5 < edgeRatio q10 C := by
    have := (abs_lt.1 hlt).1
    linarith
  unfold edgeRatio at h5
  rw [lt_div_iff₀ (by exact_mod_cast hb)] at h5
  exact_mod_cast h5

/-- `s2.6:naive-pmc`, at a coarse precision: for `ε ≥ 2`, some exact MaxCut makes Parametric MaxCut
return the cut `{3,4} | {1,2,5,6}` on Fig. 10. At `α = 4` this cut ties with the splits of the tree,
and at `α = 6` the splits of the tree tie with the empty cut; the MaxCut that prefers `{3,4}` when it
is a maximum cut, and the empty cut otherwise when no cut weighs more than `0`, returns `{3,4}` at
`α = 2, 4` and the empty cut at `α = 6, 8`. -/
theorem fig10_pmc_coarse :
    ∃ maxCut : (Fin 6 → Fin 6 → ℝ) → Finset (Fin 6), (∀ W, IsMaxCut W (maxCut W)) ∧
      ∀ ε : ℝ, 2 ≤ ε → (pmc q10 maxCut ε).1 = some {2, 3} := by
  obtain ⟨-, -, -, -, g23, b23, -⟩ := edges_q10
  refine ⟨fun W => if IsMaxCut W {2, 3} then {2, 3} else emptyFirstMaxCut W, fun W => ?_,
    fun ε hε => ?_⟩
  · dsimp only
    split_ifs with h
    exacts [h, isMaxCut_emptyFirstMaxCut W]
  -- Above `α = 4` the cut `{3,4}` weighs less than the empty cut; from `α = 6` no cut weighs more
  -- than the empty cut.
  have hnot : ∀ α : ℝ, 5 < α → ¬ IsMaxCut (weights q10 α) {2, 3} := by
    intro α hα h
    have := h ∅
    rw [cutWeight_empty, cutWeight_weights_eq, g23, b23] at this
    push_cast at this
    linarith
  have hempty : ∀ α : ℝ, 6 ≤ α → emptyFirstMaxCut (weights q10 α) = ∅ := by
    intro α hα
    unfold emptyFirstMaxCut
    rw [ite_eq_left]
    intro S
    rw [cutWeight_weights_eq]
    have f : (good q10 S : ℝ) ≤ 6 * bad q10 S := by exact_mod_cast (cuts_q10 S).2.2.1
    have hb : (0 : ℝ) ≤ bad q10 S := Nat.cast_nonneg _
    nlinarith
  -- The doubling stops at `α = 8` with `{3,4}`; the bisection of `[4, 8]` finds the empty cut at
  -- `α = 6` when it runs.
  have key : ∀ mc : ℝ → Finset (Fin 6), mc 2 = {2, 3} → mc 4 = {2, 3} → mc 6 = ∅ → mc 8 = ∅ →
      (Model.parametricMaxCut mc 12 ε).1 = some {2, 3} := by
    intro mc h2 h4 h6 h8
    have ne23 : Model.IsNonemptyCut ({2, 3} : Finset (Fin 6)) := by
      unfold Model.IsNonemptyCut
      decide
    have neE : ¬ Model.IsNonemptyCut (∅ : Finset (Fin 6)) := by simp [Model.IsNonemptyCut]
    unfold Model.parametricMaxCut
    rw [Model.doubling, dite_eq_left (by norm_num), h2, ite_eq_left ne23]
    norm_num only
    rw [Model.doubling, dite_eq_left (by norm_num), h4, ite_eq_left ne23]
    norm_num only
    rw [Model.doubling, dite_eq_left (by norm_num), h8, ite_eq_right neE]
    dsimp only
    rw [ite_eq_right (by norm_num), Model.bisection]
    by_cases hε4 : ε < 4
    · rw [dite_eq_left ⟨by linarith, by linarith⟩]
      norm_num only
      rw [h6, ite_eq_right neE, Model.bisection, dite_eq_right (by intro h; linarith [h.2])]
    · rw [dite_eq_right (by intro h; linarith [h.2])]
  have hEg : goodEdgeCount q10 = 12 := by
    rw [goodEdgeCount_eq, show q10.card = 3 by decide]
    norm_num
  unfold pmc
  rw [hEg]
  apply key
  · exact ite_eq_left (isMaxCut_q10 (by norm_num) (by norm_num))
  · exact ite_eq_left (isMaxCut_q10 (by norm_num) (by norm_num))
  · exact (ite_eq_right (hnot 6 (by norm_num))).trans (hempty 6 le_rfl)
  · exact (ite_eq_right (hnot 8 (by norm_num))).trans (hempty 8 (by norm_num))

/-! ### The obstacle for the edge ratio -/

/-- The tree with the cherries `{1,5}`, `{2,6}` and `{3,4}` around a centre (the paper's
numbering). -/
def treeSnow : Finset (Finset (Fin 6)) := splitTree {{0, 4}, {1, 5}, {2, 3}}

/-- One short quartet for each internal edge of `treeSnow`: 36|15, 35|26 and 16|34. -/
def qSnow : Finset (QuartetTree (Fin 6)) :=
  {quartetTree 5 2 0 4 (by decide), quartetTree 4 2 1 5 (by decide),
    quartetTree 0 5 2 3 (by decide)}

/-- The cuts of `G(Q)` for the quartet trees `qSnow`: with `g` good and `b` bad edges, `g ≤ 5b`; a
bad edge in every nonempty cut; and a ratio above `4` only for `{3,4,5} | {1,2,6}`. -/
theorem cuts_qSnow (S : Finset (Fin 6)) :
    good qSnow S ≤ 5 * bad qSnow S ∧ (IsNonemptyCut S → 0 < bad qSnow S) ∧
      (IsNonemptyCut S → 4 * bad qSnow S < good qSnow S → S = {2, 3, 4} ∨ S = {0, 1, 5}) := by
  revert S
  simp only [qSnow, IsNonemptyCut]
  simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
  set_option synthInstance.maxSize 4000 in decide +kernel

/-- The cut `{3,4,5} | {1,2,6}` of `G(Q)` for the quartet trees `qSnow` has ten good and two bad
edges. -/
theorem edges_qSnow : good qSnow {2, 3, 4} = 10 ∧ bad qSnow {2, 3, 4} = 2 := by
  simp only [qSnow]
  simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
  decide

/-- `s2.6:naive-pmc`: "short quartets pose an obstacle on a divide and conquer approach … a naive
application of the Parametric MaxCut algorithm will return the erroneous splits": on the tree with
the cherries `{1,5}`, `{2,6}` and `{3,4}` and one short quartet for each internal edge, the only cut
of largest edge ratio, `5`, is `{3,4,5} | {1,2,6}`, which is not a split of the tree; every other
cut has ratio at most `4`, so Parametric MaxCut with an exact MaxCut and `0 < ε < 1` returns it. -/
theorem snow_obstacle :
    (∀ q ∈ qSnow, ∃ A ∈ internalSides treeSnow, IsShortFor treeSnow A q) ∧
      ratioStar qSnow = some 5 ∧ ({2, 3, 4} : Finset (Fin 6)) ∉ treeSnow ∧
      ∀ maxCut : (Fin 6 → Fin 6 → ℝ) → Finset (Fin 6),
        (∀ α, 0 < α → IsMaxCut (weights qSnow α) (maxCut (weights qSnow α))) →
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C, (pmc qSnow maxCut ε).1 = some C ∧
          (C = {2, 3, 4} ∨ C = {0, 1, 5}) ∧ C ∉ treeSnow := by
  obtain ⟨g234, b234⟩ := edges_qSnow
  have hnp : ¬ HasPerfectCut qSnow := fun ⟨S, hS, hp⟩ => ((cuts_qSnow S).2.1 hS).ne' hp
  have h234 : IsNonemptyCut ({2, 3, 4} : Finset (Fin 6)) := by unfold IsNonemptyCut; decide
  have hr : edgeRatio qSnow {2, 3, 4} = 5 := by
    unfold edgeRatio
    rw [g234, b234]
    norm_num
  have hopt : IsRatioOptimal qSnow {2, 3, 4} := ⟨h234, by rw [b234]; norm_num, fun S' _ hb' => by
    rw [hr]
    unfold edgeRatio
    rw [div_le_iff₀ (by exact_mod_cast hb')]
    exact_mod_cast (cuts_qSnow S').1⟩
  have hrs : ratioStar qSnow = some 5 := by rw [ratioStar_eq_of_isRatioOptimal hnp hopt, hr]
  refine ⟨?_, hrs, by decide, fun maxCut hmc ε hε hε1 => ?_⟩
  · intro q hq
    simp only [qSnow, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨{0, 4}, by decide, ?_⟩
      unfold IsShortFor DefinesEdge
      set_option synthInstance.maxSize 4000 in decide +kernel
    · refine ⟨{1, 5}, by decide, ?_⟩
      unfold IsShortFor DefinesEdge
      set_option synthInstance.maxSize 4000 in decide +kernel
    · refine ⟨{2, 3}, by decide, ?_⟩
      unfold IsShortFor DefinesEdge
      set_option synthInstance.maxSize 4000 in decide +kernel
  -- The cut returned has ratio above `4`: it is `{3,4,5} | {1,2,6}`.
  obtain ⟨C, hC, hne, hb, hlt⟩ := observation7 maxCut hmc hε hε1 hrs
  have h4 : 4 < edgeRatio qSnow C := by
    have := (abs_lt.1 hlt).1
    linarith
  unfold edgeRatio at h4
  rw [lt_div_iff₀ (by exact_mod_cast hb)] at h4
  have hC' := (cuts_qSnow C).2.2 hne (by exact_mod_cast h4)
  refine ⟨C, hC, hC', ?_⟩
  rcases hC' with rfl | rfl <;> decide

/-- The linked system of quartet trees of Moan and Rusinko (Involve 9 (2016) 171-180): 12|35, 13|45
and 14|56, which only the tree of Fig. 6a displays. -/
def qLinked : Finset (QuartetTree (Fin 6)) :=
  {quartetTree 0 1 2 4 (by decide), quartetTree 0 2 3 4 (by decide),
    quartetTree 0 3 4 5 (by decide)}

/-- The cuts of `G(Q)` for the quartet trees `qLinked`: with `g` good and `b` bad edges, `g ≤ 5b`; a
bad edge in every nonempty cut; and a ratio above `4` only for `{1,2,4} | {3,5,6}`. -/
theorem cuts_qLinked (S : Finset (Fin 6)) :
    good qLinked S ≤ 5 * bad qLinked S ∧ (IsNonemptyCut S → 0 < bad qLinked S) ∧
      (IsNonemptyCut S → 4 * bad qLinked S < good qLinked S → S = {0, 1, 3} ∨ S = {2, 4, 5}) := by
  revert S
  simp only [qLinked, IsNonemptyCut]
  simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
  set_option synthInstance.maxSize 4000 in decide +kernel

/-- The cut `{1,2,4} | {3,5,6}` of `G(Q)` for the quartet trees `qLinked` has ten good and two bad
edges. -/
theorem edges_qLinked : good qLinked {0, 1, 3} = 10 ∧ bad qLinked {0, 1, 3} = 2 := by
  simp only [qLinked]
  simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
  decide

/-- The edge ratio misleads Parametric MaxCut on a consistent, definitive set of quartet trees:
Moan and Rusinko's linked system 12|35, 13|45, 14|56, which the tree of Fig. 6a displays, has its
only cut of largest edge ratio, `5`, at `{1,2,4} | {3,5,6}`, which is not a split of that tree (each of
its splits has ratio `4`); Parametric MaxCut with an exact MaxCut and `0 < ε < 1` returns it. Moan and
Rusinko report that QMC does not return a fully resolved tree on this system. -/
theorem linked_obstacle :
    (∀ q ∈ qLinked, Displays tree6a q) ∧ ratioStar qLinked = some 5 ∧
      ({0, 1, 3} : Finset (Fin 6)) ∉ tree6a ∧
      ∀ maxCut : (Fin 6 → Fin 6 → ℝ) → Finset (Fin 6),
        (∀ α, 0 < α → IsMaxCut (weights qLinked α) (maxCut (weights qLinked α))) →
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C, (pmc qLinked maxCut ε).1 = some C ∧
          (C = {0, 1, 3} ∨ C = {2, 4, 5}) ∧ C ∉ tree6a := by
  obtain ⟨g013, b013⟩ := edges_qLinked
  have hnp : ¬ HasPerfectCut qLinked := fun ⟨S, hS, hp⟩ => ((cuts_qLinked S).2.1 hS).ne' hp
  have h013 : IsNonemptyCut ({0, 1, 3} : Finset (Fin 6)) := by unfold IsNonemptyCut; decide
  have hr : edgeRatio qLinked {0, 1, 3} = 5 := by
    unfold edgeRatio
    rw [g013, b013]
    norm_num
  have hopt : IsRatioOptimal qLinked {0, 1, 3} := ⟨h013, by rw [b013]; norm_num, fun S' _ hb' => by
    rw [hr]
    unfold edgeRatio
    rw [div_le_iff₀ (by exact_mod_cast hb')]
    exact_mod_cast (cuts_qLinked S').1⟩
  have hrs : ratioStar qLinked = some 5 := by rw [ratioStar_eq_of_isRatioOptimal hnp hopt, hr]
  refine ⟨?_, hrs, by decide, fun maxCut hmc ε hε hε1 => ?_⟩
  · intro q hq
    simp only [qLinked, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> unfold Displays <;> decide
  -- The cut returned has ratio above `4`: it is `{1,2,4} | {3,5,6}`.
  obtain ⟨C, hC, hne, hb, hlt⟩ := observation7 maxCut hmc hε hε1 hrs
  have h4 : 4 < edgeRatio qLinked C := by
    have := (abs_lt.1 hlt).1
    linarith
  unfold edgeRatio at h4
  rw [lt_div_iff₀ (by exact_mod_cast hb)] at h4
  have hC' := (cuts_qLinked C).2.2 hne (by exact_mod_cast h4)
  refine ⟨C, hC, hC', ?_⟩
  rcases hC' with rfl | rfl <;> decide

end Qmc.Examples
