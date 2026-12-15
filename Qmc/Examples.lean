module

public import Qmc.Algorithm
public import Phylogenetics.Hierarchy.Defs

/-!
# The examples of Sections 2.2-2.5, and counterexamples

The taxa of a figure are `Fin n`, the paper's taxon `k` being `k - 1` (`0` is the paper's `1`).

* Fig. 2 (`fig:2`): a tree on five taxa and the two quartet trees 12|34 and 13|45 it induces.
* Fig. 4 (`fig:4`, `s2.2:multi`, `obs:4:ex`): the graph of these two quartet trees and its cuts.
* Fig. 5 (`fig:5`): between 1 and 2, and between 4 and 5, only bad edges; `{1,2,3} | {4,5}` is a split
  of the tree of Fig. 2.
* Fig. 6 (`s2.5:fig6`): a naive divide and conquer of the type of Aho et al. builds a wrong tree from
  the quartet trees 12|34, 13|45, 34|56.
* Figs. 7-8 (`s2.5:fig8`): QMC, with splits consistent with the quartets at every step, the first
  one being the one that misleads the naive algorithm, returns the tree of Fig. 6a.
* The gap in the proof of the Claim (`claim_base_case_gap`).
* Observation 7 fails for `ε ≥ 1` (`observation7_false`), and step 3 of Parametric MaxCut can return
  a cut with a bad edge as "the perfect cut found" (`step3_not_perfect`).
-/

@[expose] public noncomputable section

namespace Qmc.Examples

open Finset Phylogenetics Phylogenetics.Amalgamation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unrooted tree with the nontrivial sides `A`: the star with the sides of `A` and their
complements added. -/
def splitTree (A : Finset (Finset V)) : Finset (Finset V) :=
  Phylogenetics.starTree V ∪ A ∪ A.image compl

/-! ### Computing with concrete trees and quartet trees -/

/-- A family of sides on at least two taxa is an unrooted tree when its sides are nonempty and
proper, it is closed under complement, it has the singletons, and its sides are pairwise
compatible. -/
theorem isUnrootedTree_of_laws {T : Finset (Finset V)} (h2 : 2 ≤ Fintype.card V)
    (hne : ∀ A ∈ T, A.Nonempty ∧ Aᶜ.Nonempty ∧ Aᶜ ∈ T) (hs : ∀ x : V, {x} ∈ T)
    (hc : ∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) : IsUnrootedTree T :=
  (isUnrootedTree_iff h2 T).2 ⟨fun A hA => (hne A hA).1, fun A hA => (hne A hA).2.1,
    fun A hA => (hne A hA).2.2, hs, hc⟩

/-- The good edges of `ab|cd` in the cut `S`:
`|S ∩ {a,b}| |Sᶜ ∩ {c,d}| + |S ∩ {c,d}| |Sᶜ ∩ {a,b}|`. -/
theorem goodIn_quartetTree (S : Finset V) {a b c d : V} (h : ({a, b, c, d} : Finset V).card = 4) :
    goodIn (quartetTree a b c d h) S =
      (S ∩ {a, b}).card * (Sᶜ ∩ {c, d}).card + (S ∩ {c, d}).card * (Sᶜ ∩ {a, b}).card := by
  obtain ⟨-, hac, had, hbc, hbd, -⟩ := Finset.ne_of_card_four h
  exact goodIn_eq_of_val (quartetTree_val a b c d h) (by simp [disjoint_left, hac, had, hbc, hbd]) S

/-- The bad edges of `ab|cd` in the cut `S`:
`|S ∩ {a,b}| |Sᶜ ∩ {a,b}| + |S ∩ {c,d}| |Sᶜ ∩ {c,d}|`. -/
theorem badIn_quartetTree (S : Finset V) {a b c d : V} (h : ({a, b, c, d} : Finset V).card = 4) :
    badIn (quartetTree a b c d h) S =
      (S ∩ {a, b}).card * (Sᶜ ∩ {a, b}).card + (S ∩ {c, d}).card * (Sᶜ ∩ {c, d}).card := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four h
  exact badIn_eq_of_val (quartetTree_val a b c d h) (card_pair hab) (card_pair hcd)
    (by simp [disjoint_left, hac, had, hbc, hbd]) S

/-- The good edges of a cut for two quartet trees. -/
theorem good_pair {q r : QuartetTree V} (h : q ≠ r) (S : Finset V) :
    good {q, r} S = goodIn q S + goodIn r S :=
  sum_pair h

/-- The bad edges of a cut for two quartet trees. -/
theorem bad_pair {q r : QuartetTree V} (h : q ≠ r) (S : Finset V) :
    bad {q, r} S = badIn q S + badIn r S :=
  sum_pair h

/-- The good edges of a cut for three quartet trees. -/
theorem good_triple {p q r : QuartetTree V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (S : Finset V) : good {p, q, r} S = goodIn p S + goodIn q S + goodIn r S := by
  unfold good
  rw [sum_insert (by simp [hpq, hpr]), sum_pair hqr, add_assoc]

/-- The bad edges of a cut for three quartet trees. -/
theorem bad_triple {p q r : QuartetTree V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (S : Finset V) : bad {p, q, r} S = badIn p S + badIn q S + badIn r S := by
  unfold bad
  rw [sum_insert (by simp [hpq, hpr]), sum_pair hqr, add_assoc]

/-- The good edge between `x` and `y` in `G(Q)` counts the quartet trees of `Q` that separate
them. -/
theorem goodEdge_qWeight (Q : Finset (QuartetTree V)) (x y : V) :
    goodEdge (qWeight Q) x y =
      ((Q.filter fun q => x ∈ q.taxa ∧ y ∈ q.taxa ∧ ∀ B ∈ q.val, ¬ (x ∈ B ∧ y ∈ B)).card : ℝ) := by
  classical
  unfold goodEdge qWeight
  rw [card_filter, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (· ∈ Q)]
  rw [filter_mem_eq_inter, univ_inter, sum_eq_zero (s := univ.filter (· ∉ Q)) fun q hq => by
    simp [(mem_filter.1 hq).2], add_zero]
  refine sum_congr rfl fun q hq => ?_
  unfold Separated
  split_ifs <;> simp_all

/-- The bad edge between `x` and `y` in `G(Q)` counts the quartet trees of `Q` in which they form a
cherry. -/
theorem badEdge_qWeight (Q : Finset (QuartetTree V)) (x y : V) :
    badEdge (qWeight Q) x y = ((Q.filter fun q => ({x, y} : Finset V) ∈ q.val).card : ℝ) := by
  classical
  unfold badEdge qWeight
  rw [card_filter, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (· ∈ Q)]
  rw [filter_mem_eq_inter, univ_inter, sum_eq_zero (s := univ.filter (· ∉ Q)) fun q hq => by
    simp [(mem_filter.1 hq).2], add_zero]
  refine sum_congr rfl fun q hq => ?_
  split_ifs <;> simp_all

/-- The weight of a cut of `G(Q)`: its good edges, less `α` times its bad edges. -/
theorem cutWeight_weights_eq (Q : Finset (QuartetTree V)) (α : ℝ) (S : Finset V) :
    cutWeight (weights Q α) S = (good Q S : ℝ) - α * bad Q S :=
  cutWeight_weights Q α S

/-- A cut of positive weight is a nonempty cut. -/
theorem isNonemptyCut_of_pos {W : V → V → ℝ} {S : Finset V} (h : 0 < cutWeight W S) :
    IsNonemptyCut S := by
  refine ⟨ne_empty_iff_nonempty.1 fun hS => ?_, ne_empty_iff_nonempty.1 fun hS => ?_⟩
  · rw [hS, cutWeight_empty] at h
    exact lt_irrefl 0 h
  · unfold cutWeight at h
    rw [hS] at h
    simp at h

/-! ### Figs. 2, 4, 5 -/

/-- The quartet trees of Figs. 2, 4 and 5: 12|34 and 13|45. -/
def q4 : Finset (QuartetTree (Fin 5)) :=
  {quartetTree 0 1 2 3 (by decide), quartetTree 0 2 3 4 (by decide)}

/-- The tree of Fig. 2a: the cherries `{1,2}` and `{4,5}`, with `3` between them. -/
def tree2 : Finset (Finset (Fin 5)) := splitTree {{0, 1}, {0, 1, 2}}

/-- `fig:2`: the tree of Fig. 2a is an unrooted tree on five taxa, and it satisfies the two quartet
trees of Fig. 2b, which it induces. -/
theorem fig2 : IsUnrootedTree tree2 ∧ ∀ q ∈ q4, Displays tree2 q := by
  refine ⟨isUnrootedTree_of_laws (by simp) (by decide) (by decide) (by decide +kernel), ?_⟩
  intro q hq
  simp only [q4, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl <;> unfold Displays <;> decide

/-- `s2.2:multi`: "between two nodes in `G(Q)` there can be good and bad edges simultaneously,
originated from different quartets. For example, in Fig. 4 there are one good edge and one bad edge
between nodes 1 and 3 originated from quartets ((1,2),(3,4)) and ((1,3),(4,5)), respectively." -/
theorem fig4_multi : goodEdge (qWeight q4) 0 2 = 1 ∧ badEdge (qWeight q4) 0 2 = 1 := by
  rw [goodEdge_qWeight, badEdge_qWeight]
  constructor <;> exact_mod_cast (by decide)

/-- `fig:4`: "A cut separating {1,2,5} from {3,4}, therefore, satisfies quartet ((1,2),(3,4)) but
violates ((1,3),(4,5)), and hence contains six good and two bad edges." -/
theorem fig4_cut :
    Satisfies {0, 1, 4} (quartetTree 0 1 2 3 (by decide)) ∧
      Violates {0, 1, 4} (quartetTree 0 2 3 4 (by decide)) ∧
      good q4 {0, 1, 4} = 6 ∧ bad q4 {0, 1, 4} = 2 := by
  refine ⟨by unfold Satisfies; decide, by unfold Violates; decide, ?_, ?_⟩
  · rw [q4, good_pair, goodIn_quartetTree, goodIn_quartetTree] <;> decide
  · rw [q4, bad_pair, badIn_quartetTree, badIn_quartetTree] <;> decide

/-- `obs:4:ex`: "in Fig. 4, the cut ({1}, V ∖ {1}) has two bad and four good edges, the cut
({2}, V ∖ {2}) has one bad and two good edges". -/
theorem fig4_singletons : good q4 {0} = 4 ∧ bad q4 {0} = 2 ∧ good q4 {1} = 2 ∧ bad q4 {1} = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q4, good_pair, goodIn_quartetTree, goodIn_quartetTree] <;> decide
  · rw [q4, bad_pair, badIn_quartetTree, badIn_quartetTree] <;> decide
  · rw [q4, good_pair, goodIn_quartetTree, goodIn_quartetTree] <;> decide
  · rw [q4, bad_pair, badIn_quartetTree, badIn_quartetTree] <;> decide

/-- `fig:5`: "points 1 and 2 are positioned nearby as well as points 4 and 5 as they are separated by
bad edges only", and "the hyperplane separates {1,2,3} from {4,5} which is indeed a split in the tree
induced by these two quartet trees (see Fig. 2)". -/
theorem fig5 :
    goodEdge (qWeight q4) 0 1 = 0 ∧ badEdge (qWeight q4) 0 1 = 1 ∧
      goodEdge (qWeight q4) 3 4 = 0 ∧ badEdge (qWeight q4) 3 4 = 1 ∧ ({0, 1, 2} : Finset (Fin 5)) ∈ tree2 := by
  simp only [goodEdge_qWeight, badEdge_qWeight]
  refine ⟨?_, ?_, ?_, ?_, by decide⟩ <;> exact_mod_cast (by decide)

/-! ### Figs. 6-8 -/

/-- The quartet trees of Figs. 6 and 8: 12|34, 13|45 and 34|56. -/
def q6 : Finset (QuartetTree (Fin 6)) :=
  {quartetTree 0 1 2 3 (by decide), quartetTree 0 2 3 4 (by decide),
    quartetTree 2 3 4 5 (by decide)}

/-- The tree of Fig. 6a: the cherries `{1,2}` and `{5,6}`, with `3` and `4` between them. -/
def tree6a : Finset (Finset (Fin 6)) := splitTree {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}}

/-- The naive divide and conquer of the type of Aho et al. (`s2.5:fig6`), with the split `split A` of
each set of taxa `A`: a part without quartet trees inside it is a star, and otherwise the trees of
the two parts hang under a common root. Its result is the set of clusters of that rooted tree, with a
budget of `n` steps. -/
def naiveClusters (Q : Finset (QuartetTree V)) (split : Finset V → Finset V) :
    ℕ → Finset V → Finset (Finset V)
  | 0, A => insert A (A.image singleton)
  | n + 1, A =>
    if Q.filter (fun q => q.taxa ⊆ A) = ∅ then insert A (A.image singleton)
    else insert A (naiveClusters Q split n (split A) ∪ naiveClusters Q split n (A \ split A))

/-- The unrooted tree of the naive divide and conquer. -/
def naiveTree (Q : Finset (QuartetTree V)) (split : Finset V → Finset V) : Finset (Finset V) :=
  unroot (naiveClusters Q split (Fintype.card V) univ)

/-- The order of splits of Fig. 6: `({1,2}, {3,4,5,6})`, then `({3,4}, {5,6})`. -/
def split6 (A : Finset (Fin 6)) : Finset (Fin 6) :=
  if A = univ then {0, 1} else if A = {2, 3, 4, 5} then {2, 3} else A

/-- `s2.5:fig6`: the naive recursion with the splits `({1,2}, {3,4,5,6})` and `({3,4}, {5,6})`
produces the tree of Fig. 6b, which has the split `{3,4} | {1,2,5,6}`; this is not a split of the
tree of Fig. 6a, and the tree of Fig. 6b violates 13|45. "Both splits are correct and are supported
by the set of quartets": `{1,2} | {3,4,5,6}` is a split of the tree of Fig. 6a, which `{1,2,3,4} |
{5,6}` restricts to `{3,4} | {5,6}` on `{3,4,5,6}`, and they satisfy 12|34 and 34|56. -/
theorem fig6 :
    naiveTree q6 split6 = splitTree {{0, 1}, {2, 3}, {4, 5}} ∧
      ({2, 3} : Finset (Fin 6)) ∈ naiveTree q6 split6 ∧ ({2, 3} : Finset (Fin 6)) ∉ tree6a ∧
      ({2, 3} : Finset (Fin 6))ᶜ ∉ tree6a ∧
      ¬ Displays (naiveTree q6 split6) (quartetTree 0 2 3 4 (by decide)) ∧
      ({0, 1} : Finset (Fin 6)) ∈ tree6a ∧ ({0, 1, 2, 3} : Finset (Fin 6)) ∈ tree6a ∧
      Satisfies {0, 1} (quartetTree 0 1 2 3 (by decide)) ∧
      Satisfies {2, 3} (quartetTree 2 3 4 5 (by decide)) := by
  have h : naiveTree q6 split6 = splitTree {{0, 1}, {2, 3}, {4, 5}} := by decide
  refine ⟨h, by rw [h]; decide, by decide, by decide, ?_, by decide, by decide,
    by unfold Satisfies; decide, by unfold Satisfies; decide⟩
  rw [h]
  unfold Displays
  decide

/-- The tree of Fig. 6a is an unrooted tree. -/
theorem isUnrootedTree_tree6a : IsUnrootedTree tree6a :=
  isUnrootedTree_of_laws (by simp) (by decide) (by decide) (by decide +kernel)

/-- The tree of Fig. 6a displays 12|34, 13|45 and 34|56. -/
theorem displays_tree6a : ∀ q ∈ q6, Displays tree6a q := by
  intro q hq
  simp only [q6, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> unfold Displays <;> decide

/-- The sides of a tree that meet 12|34, 13|45 and 34|56 in a cherry, if pairwise compatible, are
sides of the three internal splits of the tree of Fig. 6a. -/
theorem forced_sides_tree6a :
    ∀ A₁ ∈ (univ.filter fun A : Finset (Fin 6) =>
        A ∩ {0, 1, 2, 3} ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 6)))),
      ∀ A₂ ∈ (univ.filter fun A : Finset (Fin 6) =>
        A ∩ {0, 2, 3, 4} ∈ ({{0, 2}, {3, 4}} : Finset (Finset (Fin 6)))),
      ∀ A₃ ∈ (univ.filter fun A : Finset (Fin 6) =>
        A ∩ {2, 3, 4, 5} ∈ ({{2, 3}, {4, 5}} : Finset (Finset (Fin 6)))),
      (A₁ ⊆ A₂ ∨ A₂ ⊆ A₁ ∨ Disjoint A₁ A₂ ∨ A₁ ∪ A₂ = univ) →
      (A₁ ⊆ A₃ ∨ A₃ ⊆ A₁ ∨ Disjoint A₁ A₃ ∨ A₁ ∪ A₃ = univ) →
      (A₂ ⊆ A₃ ∨ A₃ ⊆ A₂ ∨ Disjoint A₂ A₃ ∨ A₂ ∪ A₃ = univ) →
      A₁ ∈ ({{0, 1}, {0, 1}ᶜ} : Finset (Finset (Fin 6))) ∧
        A₂ ∈ ({{0, 1, 2}, {0, 1, 2}ᶜ} : Finset (Finset (Fin 6))) ∧
        A₃ ∈ ({{4, 5}, {4, 5}ᶜ} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- A nonempty proper side compatible with the three internal splits of the tree of Fig. 6a is a
side of that tree. -/
theorem mem_tree6a_of_compatible :
    ∀ B : Finset (Fin 6), ∀ A₁ ∈ ({{0, 1}, {0, 1}ᶜ} : Finset (Finset (Fin 6))),
      ∀ A₂ ∈ ({{0, 1, 2}, {0, 1, 2}ᶜ} : Finset (Finset (Fin 6))),
      ∀ A₃ ∈ ({{4, 5}, {4, 5}ᶜ} : Finset (Finset (Fin 6))),
      B.Nonempty → Bᶜ.Nonempty →
      (B ⊆ A₁ ∨ A₁ ⊆ B ∨ Disjoint B A₁ ∨ B ∪ A₁ = univ) →
      (B ⊆ A₂ ∨ A₂ ⊆ B ∨ Disjoint B A₂ ∨ B ∪ A₂ = univ) →
      (B ⊆ A₃ ∨ A₃ ⊆ B ∨ Disjoint B A₃ ∨ B ∪ A₃ = univ) → B ∈ tree6a := by
  set_option synthInstance.maxSize 2000 in decide +kernel

/-- The sides of the tree of Fig. 6a: those of its pendant edges and of its three internal
splits. -/
theorem mem_tree6a_cases :
    ∀ B ∈ tree6a, (∃ x, B = {x} ∨ B = {x}ᶜ) ∨
      B ∈ ({{0, 1}, {0, 1}ᶜ} : Finset (Finset (Fin 6))) ∨
      B ∈ ({{0, 1, 2}, {0, 1, 2}ᶜ} : Finset (Finset (Fin 6))) ∨
      B ∈ ({{4, 5}, {4, 5}ᶜ} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The tree of Fig. 6a is the only unrooted tree on six taxa that satisfies the three quartet trees
12|34, 13|45 and 34|56. -/
theorem eq_tree6a {T : Finset (Finset (Fin 6))} (hT : IsUnrootedTree T)
    (hd : ∀ q ∈ q6, Displays T q) : T = tree6a := by
  have hS := (isUnrootedTree_iff (by simp) T).1 hT
  obtain ⟨A₁, hA₁, h₁⟩ := hd (quartetTree 0 1 2 3 (by decide)) (by simp [q6])
  obtain ⟨A₂, hA₂, h₂⟩ := hd (quartetTree 0 2 3 4 (by decide)) (by simp [q6])
  obtain ⟨A₃, hA₃, h₃⟩ := hd (quartetTree 2 3 4 5 (by decide)) (by simp [q6])
  rw [quartetTree_taxa, quartetTree_val] at h₁ h₂ h₃
  obtain ⟨e₁, e₂, e₃⟩ := forced_sides_tree6a A₁ (mem_filter.2 ⟨mem_univ _, h₁⟩)
    A₂ (mem_filter.2 ⟨mem_univ _, h₂⟩) A₃ (mem_filter.2 ⟨mem_univ _, h₃⟩)
    (hS.compatible A₁ hA₁ A₂ hA₂) (hS.compatible A₁ hA₁ A₃ hA₃) (hS.compatible A₂ hA₂ A₃ hA₃)
  -- Both sides of each forced split are sides of `T`.
  have both : ∀ A ∈ T, ∀ P : Finset (Fin 6), A ∈ ({P, Pᶜ} : Finset (Finset (Fin 6))) →
      P ∈ T ∧ Pᶜ ∈ T := by
    intro A hA P hP
    rcases mem_insert.1 hP with rfl | hP
    · exact ⟨hA, hS.compl_mem _ hA⟩
    · rw [mem_singleton.1 hP] at hA
      exact ⟨by simpa using hS.compl_mem _ hA, hA⟩
  ext B
  constructor
  · intro hB
    exact mem_tree6a_of_compatible B A₁ e₁ A₂ e₂ A₃ e₃ (hS.nonempty B hB) (hS.compl_nonempty B hB)
      (hS.compatible B hB A₁ hA₁) (hS.compatible B hB A₂ hA₂) (hS.compatible B hB A₃ hA₃)
  · intro hB
    have pair : ∀ A ∈ T, ∀ P : Finset (Fin 6), A ∈ ({P, Pᶜ} : Finset (Finset (Fin 6))) →
        B ∈ ({P, Pᶜ} : Finset (Finset (Fin 6))) → B ∈ T := by
      intro A hA P hP hBP
      obtain ⟨h, h'⟩ := both A hA P hP
      rcases mem_insert.1 hBP with rfl | hBP
      · exact h
      · rw [mem_singleton.1 hBP]
        exact h'
    rcases mem_tree6a_cases B hB with ⟨x, rfl | rfl⟩ | h | h | h
    · exact hS.singleton_mem x
    · exact hS.compl_mem _ (hS.singleton_mem x)
    · exact pair A₁ hA₁ _ e₁ h
    · exact pair A₂ hA₂ _ e₂ h
    · exact pair A₃ hA₃ _ e₃ h

/-- `s2.5:fig8`: the first split of Fig. 8, `{1,2} | {3,4,5,6}`, the one that misleads the naive
algorithm, is consistent with the quartet trees; it satisfies 12|34, and passes 13|45 to the
subproblem on `{3,4,5,6}` as `((x,3),(4,5))`. -/
theorem fig8_first_split :
    SplitConsistent q6 {0, 1} ∧ Satisfies {0, 1} (quartetTree 0 1 2 3 (by decide)) ∧
      Defers {0, 1} (quartetTree 0 2 3 4 (by decide)) := by
  exact ⟨⟨by decide, by decide, tree6a, isUnrootedTree_tree6a, by decide, displays_tree6a⟩,
    by unfold Satisfies; decide, by unfold Defers; decide⟩

/-- `fig:7`: "The two subtrees are joined by removing the two artificial nodes and connecting their
corresponding two pendant edges": the tree `((1,2),(3,x₁))` on `{1,2,3}` with `x₁`, and the tree
`((4,x₂),(5,6))` on `{4,5,6}` with `x₂`, joined at `x₁` and `x₂`, give the tree of Fig. 7b, which is
that of Fig. 6a. -/
theorem fig7 :
    conquer ({0, 1, 2} : Finset (Fin 6))
        (splitTree {{some ⟨0, by decide⟩, some ⟨1, by decide⟩}})
        (splitTree {{some ⟨3, by decide⟩, none}}) = tree6a := by
  decide

/-- `s2.5:fig8`: Fig. 8a. After the split `{1,2} | {3,4,5,6}`, the subproblem on `{1,2}` (with its
artificial taxon `x`) receives no quartet tree, and the one on `{3,4,5,6}` (with `x`) receives
`((x,3),(4,5))` and `((3,4),(5,6))`. The next split, `{x,3,4} | {5,6}`, defers the first, which goes
on as `((x,3),(4,y))`, and satisfies the second. -/
theorem fig8_subproblems :
    subQuartets ({0, 1} : Finset (Fin 6)) q6 = ∅ ∧
      subQuartets ({0, 1} : Finset (Fin 6))ᶜ q6 =
        {quartetTree none (some ⟨2, by decide⟩) (some ⟨3, by decide⟩) (some ⟨4, by decide⟩)
            (by decide),
          quartetTree (some ⟨2, by decide⟩) (some ⟨3, by decide⟩) (some ⟨4, by decide⟩)
            (some ⟨5, by decide⟩) (by decide)} ∧
      Defers {none, some ⟨2, by decide⟩, some ⟨3, by decide⟩}
        (quartetTree none (some ⟨2, by decide⟩) (some ⟨3, by decide⟩) (some ⟨4, by decide⟩)
          (by decide) : QuartetTree (Option (({0, 1} : Finset (Fin 6))ᶜ : Finset (Fin 6)))) ∧
      Satisfies {none, some ⟨2, by decide⟩, some ⟨3, by decide⟩}
        (quartetTree (some ⟨2, by decide⟩) (some ⟨3, by decide⟩) (some ⟨4, by decide⟩)
          (some ⟨5, by decide⟩) (by decide) :
          QuartetTree (Option (({0, 1} : Finset (Fin 6))ᶜ : Finset (Fin 6)))) := by
  classical
  refine ⟨?_, ?_, by unfold Defers; decide, by unfold Satisfies; decide⟩
  · refine eq_empty_of_forall_notMem fun r hr => ?_
    obtain ⟨q, hq, h1, -⟩ := (mem_filter.1 hr).2
    simp only [q6, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> revert h1 <;> decide
  · ext r
    simp only [subQuartets, mem_filter, mem_univ, true_and, q6, mem_insert, mem_singleton,
      or_and_right, exists_or, exists_eq_left, IsLift]
    constructor
    · rintro (⟨hc, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
      · exact absurd hc (by decide)
      · exact Or.inl (Subtype.ext (h.trans (by decide)))
      · exact Or.inr (Subtype.ext (h.trans (by decide)))
    · rintro (rfl | rfl) <;> decide

/-- `s2.5:fig8`: "We illustrate how the algorithm handles the same set of quartets and the same
problematic order of splits": QMC, with a divide step that returns at every step a split consistent
with the quartets of that step (the first being `{1,2} | {3,4,5,6}`), returns the tree of
Fig. 6a. -/
theorem fig8 (divide : Divide) (hfirst : divide q6 = some {0, 1})
    (hsteps : EveryStep divide SplitConsistent (Fin 6) q6) : qmc divide q6 = some tree6a := by
  -- The first split plays no role: every run with consistent splits returns the same tree.
  have _ := hfirst
  obtain ⟨T, hT, hTu, hTd⟩ :=
    claim_divide divide ⟨tree6a, isUnrootedTree_tree6a, displays_tree6a⟩ hsteps
  rw [hT, eq_tree6a hTu hTd]

/-! ### The gap in the proof of the Claim -/

/-- The quartet trees 12|34 and 15|34 of the counterexample to the base case of the Claim's proof. -/
def qGap : Finset (QuartetTree (Fin 5)) :=
  {quartetTree 0 1 2 3 (by decide), quartetTree 0 4 2 3 (by decide)}

/-- `claim:gap`: the proof of the Claim inducts on the number of splits of the tree `T` consistent
with the quartets, and its base case reads "For `k = 1`, the algorithm finds the single split and no
quartet passes to further step". The Claim's hypothesis gives a split consistent with the quartets,
not a split of `T`. Here `T` has the single split `{1,2,5} | {3,4}` and satisfies 12|34 and 15|34;
the split `{1,2} | {3,4,5}` is consistent with them, and it defers 15|34. -/
theorem claim_base_case_gap :
    IsUnrootedTree (splitTree {({0, 1, 4} : Finset (Fin 5))}) ∧
      (∀ q ∈ qGap, Displays (splitTree {({0, 1, 4} : Finset (Fin 5))}) q) ∧
      internalSides (splitTree {({0, 1, 4} : Finset (Fin 5))}) = {{0, 1, 4}, {2, 3}} ∧
      SplitConsistent qGap {0, 1} ∧ Defers {0, 1} (quartetTree 0 4 2 3 (by decide)) := by
  have hd : ∀ T : Finset (Finset (Fin 5)), ({0, 1, 4} : Finset (Fin 5)) ∈ T →
      ∀ q ∈ qGap, Displays T q := by
    intro T hT q hq
    simp only [qGap, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨{0, 1, 4}, hT, by decide⟩
    · exact ⟨{0, 1, 4}, hT, by decide⟩
  refine ⟨isUnrootedTree_of_laws (by simp) (by decide) (by decide) (by decide +kernel),
    hd _ (by decide), by decide, ⟨by decide, by decide, splitTree {{0, 1}, {0, 1, 4}},
      isUnrootedTree_of_laws (by simp) (by decide) (by decide) (by decide +kernel), by decide,
      hd _ (by decide)⟩, by unfold Defers; decide⟩

/-! ### Parametric MaxCut: Observation 7 for `ε ≥ 1`, and step 3 -/

/-- The three quartet trees on four taxa, 12|34, 13|24 and 14|23. -/
def q3 : Finset (QuartetTree (Fin 4)) :=
  {quartetTree 0 1 2 3 (by decide), quartetTree 0 2 1 3 (by decide),
    quartetTree 0 3 1 2 (by decide)}

open scoped Classical in
/-- An exact MaxCut that returns the empty cut when no cut weighs more than `0`. -/
def emptyFirstMaxCut {U : Type*} [Fintype U] [DecidableEq U] (W : U → U → ℝ) : Finset U :=
  if ∀ S : Finset U, cutWeight W S ≤ 0 then ∅
  else (univ.exists_max_image (cutWeight W) univ_nonempty).choose

/-- `emptyFirstMaxCut` returns a maximum cut. -/
theorem isMaxCut_emptyFirstMaxCut {U : Type*} [Fintype U] [DecidableEq U] (W : U → U → ℝ) :
    IsMaxCut W (emptyFirstMaxCut W) := by
  unfold emptyFirstMaxCut
  split_ifs with h
  · intro S'
    rw [cutWeight_empty]
    exact h S'
  · exact fun S' =>
      (univ.exists_max_image (cutWeight W) univ_nonempty).choose_spec.2 S' (mem_univ _)

/-- `obs:7:false`: Observation 7 fails for `ε ≥ 1`. On the three quartet trees on four taxa every cut
has ratio 2, so that `ρ* = 2`, and at `α = 2` every cut weighs `0`: an exact MaxCut may return the
empty cut. Then `b_u = 2`, `b_l = 1`, step 6 never runs for `ε ≥ 1`, and no cut is returned. -/
theorem observation7_false :
    ratioStar q3 = some 2 ∧ (∀ W : Fin 4 → Fin 4 → ℝ, IsMaxCut W (emptyFirstMaxCut W)) ∧
      ∀ ε : ℝ, 1 ≤ ε → (pmc q3 emptyFirstMaxCut ε).1 = none := by
  -- Every cut has twice as many good edges as bad ones, and every nonempty cut has a bad edge.
  have hgb : ∀ S : Finset (Fin 4), good q3 S = 2 * bad q3 S := by
    simp only [q3]
    simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
    decide
  have hpos : ∀ S : Finset (Fin 4), IsNonemptyCut S → 0 < bad q3 S := by
    simp only [q3, IsNonemptyCut]
    simp (disch := decide) only [bad_triple, badIn_quartetTree]
    decide
  have hnp : ¬ HasPerfectCut q3 := fun ⟨S, hS, hp⟩ => (hpos S hS).ne' hp
  have hr : ∀ S, 0 < bad q3 S → edgeRatio q3 S = 2 := by
    intro S hS
    have : (bad q3 S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    unfold edgeRatio
    rw [hgb S]
    push_cast
    field_simp
  have h0 : IsNonemptyCut ({0} : Finset (Fin 4)) := by unfold IsNonemptyCut; decide
  have hopt : IsRatioOptimal q3 {0} :=
    ⟨h0, hpos _ h0, fun S' hS' hb => by rw [hr S' hb, hr _ (hpos _ h0)]⟩
  refine ⟨by rw [ratioStar_eq_of_isRatioOptimal hnp hopt, hr _ (hpos _ h0)],
    isMaxCut_emptyFirstMaxCut, ?_⟩
  intro ε hε
  have hEg : goodEdgeCount q3 = 12 := by
    rw [goodEdgeCount_eq, show q3.card = 3 by decide]
    norm_num
  have hmc : emptyFirstMaxCut (weights q3 2) = ∅ := by
    unfold emptyFirstMaxCut
    rw [ite_eq_left]
    intro S
    rw [cutWeight_weights_eq, hgb S]
    push_cast
    ring_nf
    exact le_refl _
  -- The doubling stops at `α = 2` with no cut found, and the bisection of `[1, 2]` does not run.
  have hempty : ¬ Model.IsNonemptyCut (∅ : Finset (Fin 4)) := by simp [Model.IsNonemptyCut]
  unfold pmc Model.parametricMaxCut
  rw [hEg, Model.doubling, dite_eq_left (by norm_num), hmc, ite_eq_right hempty]
  dsimp only
  rw [ite_eq_right (by norm_num), Model.bisection, dite_eq_right (by intro h; linarith [h.2])]

/-- The quartet trees `ab|cd`, `ab|ce`, `ac|de`. -/
def q5 : Finset (QuartetTree (Fin 5)) :=
  {quartetTree 0 1 2 3 (by decide), quartetTree 0 1 2 4 (by decide),
    quartetTree 0 2 3 4 (by decide)}

/-- `alg:pmc:step3`: step 3 of Parametric MaxCut, "if `α > |E_g|` return the perfect cut found", can
return a cut with a bad edge. The quartet trees `ab|cd, ab|ce, ac|de` have no perfect cut, and
`ρ* = 10`, attained by `{a,b} | {c,d,e}` (ten good edges, one bad). For every exact MaxCut, the cuts
at `α = 2, 4, 8` are nonempty, the doubling ends at `α = 16 > 12 = |E_g|`, and step 3 returns the cut
found at `α = 8`, which has a bad edge. (Observation 6 is not contradicted: MaxCut never ran with
`α > |E_g|`.) -/
theorem step3_not_perfect :
    ¬ HasPerfectCut q5 ∧ ratioStar q5 = some 10 ∧ goodEdgeCount q5 = 12 ∧
      ∀ maxCut : (Fin 5 → Fin 5 → ℝ) → Finset (Fin 5),
        (∀ α, 0 < α → IsMaxCut (weights q5 α) (maxCut (weights q5 α))) → ∀ ε : ℝ,
        (Model.doubling (fun α => maxCut (weights q5 α)) (goodEdgeCount q5) 2 none 0).α = 16 ∧
        ∃ C, (pmc q5 maxCut ε).1 = some C ∧ 0 < bad q5 C := by
  -- Every nonempty cut has a bad edge, and a ratio at most that of `{0,1}`.
  have hpos : ∀ S : Finset (Fin 5), IsNonemptyCut S → 0 < bad q5 S := by
    simp only [q5, IsNonemptyCut]
    simp (disch := decide) only [bad_triple, badIn_quartetTree]
    decide
  have hle : ∀ S : Finset (Fin 5), good q5 S ≤ 10 * bad q5 S := by
    simp only [q5]
    simp (disch := decide) only [good_triple, bad_triple, goodIn_quartetTree, badIn_quartetTree]
    decide
  have hg : good q5 {0, 1} = 10 := by
    simp only [q5]
    simp (disch := decide) only [good_triple, goodIn_quartetTree]
    decide
  have hb : bad q5 {0, 1} = 1 := by
    simp only [q5]
    simp (disch := decide) only [bad_triple, badIn_quartetTree]
    decide
  have hnp : ¬ HasPerfectCut q5 := fun ⟨S, hS, hp⟩ => (hpos S hS).ne' hp
  have h01 : IsNonemptyCut ({0, 1} : Finset (Fin 5)) := by unfold IsNonemptyCut; decide
  have hr01 : edgeRatio q5 {0, 1} = 10 := by
    unfold edgeRatio
    rw [hg, hb]
    norm_num
  have hopt : IsRatioOptimal q5 {0, 1} := ⟨h01, by rw [hb]; norm_num, fun S' _ hb' => by
    rw [hr01]
    unfold edgeRatio
    rw [div_le_iff₀ (by exact_mod_cast hb')]
    exact_mod_cast hle S'⟩
  have hEg : goodEdgeCount q5 = 12 := by
    rw [goodEdgeCount_eq, show q5.card = 3 by decide]
    norm_num
  refine ⟨hnp, by rw [ratioStar_eq_of_isRatioOptimal hnp hopt, hr01], hEg, ?_⟩
  intro maxCut hmc ε
  -- Below `α = 10` the cut `{0,1}` weighs `10 - α > 0`: the maximum cut is nonempty.
  have hne : ∀ α : ℝ, 0 < α → α < 10 → Model.IsNonemptyCut (maxCut (weights q5 α)) := by
    intro α hα hα10
    apply isNonemptyCut_of_pos (W := weights q5 α)
    refine lt_of_lt_of_le ?_ (hmc α hα {0, 1})
    rw [cutWeight_weights_eq, hg, hb]
    push_cast
    linarith
  have hd : Model.doubling (fun α => maxCut (weights q5 α)) (goodEdgeCount q5) 2 none 0 =
      ⟨16, some (maxCut (weights q5 8)), 3⟩ := by
    rw [hEg, Model.doubling, dite_eq_left (by norm_num),
      ite_eq_left (hne 2 (by norm_num) (by norm_num))]
    norm_num only
    rw [Model.doubling, dite_eq_left (by norm_num),
      ite_eq_left (hne 4 (by norm_num) (by norm_num))]
    norm_num only
    rw [Model.doubling, dite_eq_left (by norm_num),
      ite_eq_left (hne 8 (by norm_num) (by norm_num))]
    norm_num only
    rw [Model.doubling, dite_eq_right (by norm_num)]
  refine ⟨by rw [hd], maxCut (weights q5 8), ?_, hpos _ (hne 8 (by norm_num) (by norm_num))⟩
  unfold pmc Model.parametricMaxCut
  rw [hd]
  dsimp only
  rw [ite_eq_left (by rw [hEg]; norm_num)]

end Qmc.Examples
