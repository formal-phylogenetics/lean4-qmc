module

public import Phylogenetics.Tree.Amalgamation.Cases
public import Phylogenetics.Tree.Amalgamation.Graph
import Mathlib.Tactic.IntervalCases

/-!
# The quartet graph and its cuts (Snir, Rao 2010, Sections 2.1-2.3)

The taxa are a finite type `V`, the quartet trees `Q : Finset (QuartetTree V)`. A cut `(S, S̄)` of
the graph `G(Q)` is a set `S` of taxa; `S` and `Sᶜ` are the same cut, the empty cut is `∅` (or
`univ`), and a cut is nonempty when both parts are (`IsNonemptyCut`).

* `G(Q)` (`def:GQ`): each quartet tree `ab|cd` adds the good edges `(a,c), (a,d), (b,c), (b,d)` and
  the bad edges `(a,b), (c,d)`. The edges between `x` and `y` are counted by
  `Phylogenetics.Amalgamation.goodEdge` and `badEdge` with the weight `1` on the quartet trees of
  `Q` (`qWeight`); a cut contains `goodIn q S` good and `badIn q S` bad edges of `q`, and
  `good Q S`, `bad Q S` in all (`good_eq_sum_goodEdge`, `bad_eq_sum_badEdge`).
* The four cases of a quartet tree after a partition (`def:cases`): `Satisfies`, `Violates`,
  `Defers`, `IsUnaffectedBy`, on the quartet tree as an unordered pair of cherries; they are the
  ordered cases of `Phylogenetics.Amalgamation` for every way of writing it
  (`satisfies_quartetTree_iff`, …). The paper's deferred case, `|{a, b, c, d} ∩ X'| = 3`, leaves
  out a quartet tree with one taxon in `X'`, which is deferred for `X̄'`; the cases are stated
  symmetrically in the two parts.
* **Observation 1** (`observation1`) and the count it gives (`good_eq`, `bad_eq`).
* **Eq. 1** (`eq1_maxCut`): the objective of a cut is its weight when good edges weigh `1` and bad
  edges `-α`.
-/

@[expose] public noncomputable section

namespace Qmc

open Finset Phylogenetics Phylogenetics.Amalgamation
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Cuts -/

/-- A cut `(S, S̄)` is *nonempty* when both its parts are (`def:graph`); the empty cut is
`C_∅ = (V, ∅)`. -/
def IsNonemptyCut (S : Finset V) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

/-- `def:cut-partition`: a cut of `G(Q)` is a partition of the taxa, the same for `S` and `Sᶜ`. -/
theorem isNonemptyCut_compl {S : Finset V} : IsNonemptyCut Sᶜ ↔ IsNonemptyCut S := by
  unfold IsNonemptyCut
  rw [compl_compl]
  exact And.comm

/-! ### The graph `G(Q)` -/

/-- The weight `1` on the quartet trees of `Q`, `0` on the others: the graph `G(Q)` is the quartet
graph of these weights. -/
def qWeight (Q : Finset (QuartetTree V)) (q : QuartetTree V) : ℝ := if q ∈ Q then 1 else 0

/-- The good edges of the quartet tree `q` in the cut `S`: the pairs `x ∈ S`, `y ∉ S` in different
cherries of `q`. Each edge of the cut is counted once. -/
def goodIn (q : QuartetTree V) (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => Separated q p.1 p.2).card

/-- The bad edges of the quartet tree `q` in the cut `S`: the pairs `x ∈ S`, `y ∉ S` forming a cherry
of `q`. -/
def badIn (q : QuartetTree V) (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => ({p.1, p.2} : Finset V) ∈ q.val).card

/-- The number of good edges of `G(Q)` in the cut `S`, `|E_g ∩ E_C|`. -/
def good (Q : Finset (QuartetTree V)) (S : Finset V) : ℕ := ∑ q ∈ Q, goodIn q S

/-- The number of bad edges of `G(Q)` in the cut `S`, `|E_b ∩ E_C|`. -/
def bad (Q : Finset (QuartetTree V)) (S : Finset V) : ℕ := ∑ q ∈ Q, badIn q S

omit [Fintype V] in
/-- Separation in a quartet tree is symmetric. -/
theorem separated_comm {q : QuartetTree V} {x y : V} : Separated q x y ↔ Separated q y x := by
  unfold Separated
  constructor <;> rintro ⟨hx, hy, h⟩ <;> exact ⟨hy, hx, fun B hB ⟨h1, h2⟩ => h B hB ⟨h2, h1⟩⟩

/-- A quartet tree's good edges in the cut `Sᶜ` are those in `S`. -/
theorem goodIn_compl (q : QuartetTree V) (S : Finset V) : goodIn q Sᶜ = goodIn q S := by
  unfold goodIn
  rw [compl_compl]
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, separated_comm.1 hp.2⟩
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, separated_comm.1 hp.2⟩

/-- A quartet tree's bad edges in the cut `Sᶜ` are those in `S`. -/
theorem badIn_compl (q : QuartetTree V) (S : Finset V) : badIn q Sᶜ = badIn q S := by
  unfold badIn
  rw [compl_compl]
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [pair_comm]; exact hp.2⟩
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [pair_comm]; exact hp.2⟩

/-- `def:GQ`: the good edges of `G(Q)` in a cut are those of the quartet graph of `qWeight Q`. -/
theorem good_eq_sum_goodEdge (Q : Finset (QuartetTree V)) (S : Finset V) :
    (good Q S : ℝ) = ∑ x ∈ S, ∑ y ∈ Sᶜ, goodEdge (qWeight Q) x y := by
  unfold good goodIn goodEdge qWeight
  rw [Nat.cast_sum]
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

/-- `def:GQ`: the bad edges of `G(Q)` in a cut are those of the quartet graph of `qWeight Q`. -/
theorem bad_eq_sum_badEdge (Q : Finset (QuartetTree V)) (S : Finset V) :
    (bad Q S : ℝ) = ∑ x ∈ S, ∑ y ∈ Sᶜ, badEdge (qWeight Q) x y := by
  unfold bad badIn badEdge qWeight
  rw [Nat.cast_sum]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]
  have h : ∀ x y, (∑ q : QuartetTree V, if ({x, y} : Finset V) ∈ q.val then
      (if q ∈ Q then (1 : ℝ) else 0) else 0) =
      ∑ q ∈ Q, if ({x, y} : Finset V) ∈ q.val then (1 : ℝ) else 0 := by
    intro x y
    rw [show (∑ q : QuartetTree V, if ({x, y} : Finset V) ∈ q.val then
        (if q ∈ Q then (1 : ℝ) else 0) else 0) = ∑ q : QuartetTree V, if q ∈ Q then
        (if ({x, y} : Finset V) ∈ q.val then (1 : ℝ) else 0) else 0 from
      sum_congr rfl fun q _ => by split_ifs <;> rfl]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- The cut `S` and the cut `Sᶜ` have the same good edges. -/
theorem good_compl (Q : Finset (QuartetTree V)) (S : Finset V) : good Q Sᶜ = good Q S := by
  simp only [good, goodIn_compl]

/-- The cut `S` and the cut `Sᶜ` have the same bad edges. -/
theorem bad_compl (Q : Finset (QuartetTree V)) (S : Finset V) : bad Q Sᶜ = bad Q S := by
  simp only [bad, badIn_compl]

/-- The empty cut has no edge. -/
theorem good_empty (Q : Finset (QuartetTree V)) : good Q ∅ = 0 := by
  simp [good, goodIn]

/-- The empty cut has no edge. -/
theorem bad_empty (Q : Finset (QuartetTree V)) : bad Q ∅ = 0 := by
  simp [bad, badIn]

/-! ### The four cases of a quartet tree after a partition -/

/-- `def:cases`: the partition `(S, Sᶜ)` *satisfies* the quartet tree `ab|cd` when exactly `a` and
`b`, or exactly `c` and `d`, are in `S`: `S` meets its taxa in one of its cherries. -/
def Satisfies (S : Finset V) (q : QuartetTree V) : Prop := S ∩ q.taxa ∈ q.val

/-- `def:cases`: `(S, Sᶜ)` *violates* `ab|cd` when exactly `a, c`, `a, d`, `b, c` or `b, d` are in
`S`: two taxa in `S`, not a cherry. -/
def Violates (S : Finset V) (q : QuartetTree V) : Prop :=
  (S ∩ q.taxa).card = 2 ∧ S ∩ q.taxa ∉ q.val

/-- `def:cases`: `(S, Sᶜ)` *defers* `ab|cd` when one part holds three of its taxa, the other one. -/
def Defers (S : Finset V) (q : QuartetTree V) : Prop :=
  (S ∩ q.taxa).card = 1 ∨ (S ∩ q.taxa).card = 3

/-- `def:cases`: `ab|cd` is *unaffected* by `(S, Sᶜ)` when its four taxa are in one part. -/
def IsUnaffectedBy (S : Finset V) (q : QuartetTree V) : Prop :=
  (S ∩ q.taxa).card = 0 ∨ (S ∩ q.taxa).card = 4

/-! ### The edges of one quartet tree in a cut -/

omit [Fintype V] in
/-- The taxa of a quartet tree with cherries `B` and `C` are `B ∪ C`. -/
theorem taxa_eq_of_val {q : QuartetTree V} {B C : Finset V} (hq : q.val = {B, C}) :
    q.taxa = B ∪ C := by
  unfold QuartetTree.taxa
  rw [hq, sup_insert, sup_singleton, id, id]

omit [Fintype V] in
/-- Two taxa are separated in a quartet tree exactly when they are in different cherries. -/
theorem separated_iff_of_val {q : QuartetTree V} {B C : Finset V} (hq : q.val = {B, C})
    (hBC : Disjoint B C) {x y : V} :
    Separated q x y ↔ (x ∈ B ∧ y ∈ C) ∨ (x ∈ C ∧ y ∈ B) := by
  unfold Separated
  rw [taxa_eq_of_val hq, hq]
  simp only [mem_union, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  have hx : x ∈ B → x ∉ C := fun h => disjoint_left.1 hBC h
  have hy : y ∈ B → y ∉ C := fun h => disjoint_left.1 hBC h
  tauto

/-- The good edges of a quartet tree with cherries `B` and `C` in the cut `S`:
`|S ∩ B| |Sᶜ ∩ C| + |S ∩ C| |Sᶜ ∩ B|`. -/
theorem goodIn_eq_of_val {q : QuartetTree V} {B C : Finset V} (hq : q.val = {B, C})
    (hBC : Disjoint B C) (S : Finset V) :
    goodIn q S = (S ∩ B).card * (Sᶜ ∩ C).card + (S ∩ C).card * (Sᶜ ∩ B).card := by
  have hset : (S ×ˢ Sᶜ).filter (fun p => Separated q p.1 p.2) =
      ((S ∩ B) ×ˢ (Sᶜ ∩ C)) ∪ ((S ∩ C) ×ˢ (Sᶜ ∩ B)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, mem_inter, separated_iff_of_val hq hBC]
    tauto
  have hdis : Disjoint ((S ∩ B) ×ˢ (Sᶜ ∩ C)) ((S ∩ C) ×ˢ (Sᶜ ∩ B)) := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_product, mem_inter] at h1 h2
    exact disjoint_left.1 hBC h1.1.2 h2.1.2
  unfold goodIn
  rw [hset, card_union_of_disjoint hdis, card_product, card_product]

/-- The bad edges of a quartet tree with cherries `B` and `C` in the cut `S`:
`|S ∩ B| |Sᶜ ∩ B| + |S ∩ C| |Sᶜ ∩ C|`. -/
theorem badIn_eq_of_val {q : QuartetTree V} {B C : Finset V} (hq : q.val = {B, C})
    (hB : B.card = 2) (hC : C.card = 2) (hBC : Disjoint B C) (S : Finset V) :
    badIn q S = (S ∩ B).card * (Sᶜ ∩ B).card + (S ∩ C).card * (Sᶜ ∩ C).card := by
  -- A pair `x ∈ S`, `y ∉ S` forms a cherry exactly when both are in the cherry.
  have hpair : ∀ {D : Finset V}, D.card = 2 → ∀ {x y : V}, x ∈ S → y ∉ S →
      (({x, y} : Finset V) = D ↔ x ∈ D ∧ y ∈ D) := by
    intro D hD x y hx hy
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    constructor
    · rintro rfl
      exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    · rintro ⟨hxD, hyD⟩
      exact eq_of_subset_of_card_le (s := {x, y}) (t := D)
        (insert_subset_iff.2 ⟨hxD, singleton_subset_iff.2 hyD⟩) (by rw [hD, card_pair hxy])
  have hset : (S ×ˢ Sᶜ).filter (fun p => ({p.1, p.2} : Finset V) ∈ q.val) =
      ((S ∩ B) ×ˢ (Sᶜ ∩ B)) ∪ ((S ∩ C) ×ˢ (Sᶜ ∩ C)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, mem_inter, hq, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hx, hy⟩, h | h⟩
      · exact Or.inl ⟨⟨hx, ((hpair hB hx (mem_compl.1 hy)).1 h).1⟩,
          ⟨hy, ((hpair hB hx (mem_compl.1 hy)).1 h).2⟩⟩
      · exact Or.inr ⟨⟨hx, ((hpair hC hx (mem_compl.1 hy)).1 h).1⟩,
          ⟨hy, ((hpair hC hx (mem_compl.1 hy)).1 h).2⟩⟩
    · rintro (⟨⟨hx, hxB⟩, ⟨hy, hyB⟩⟩ | ⟨⟨hx, hxC⟩, ⟨hy, hyC⟩⟩)
      · exact ⟨⟨hx, hy⟩, Or.inl ((hpair hB hx (mem_compl.1 hy)).2 ⟨hxB, hyB⟩)⟩
      · exact ⟨⟨hx, hy⟩, Or.inr ((hpair hC hx (mem_compl.1 hy)).2 ⟨hxC, hyC⟩)⟩
  have hdis : Disjoint ((S ∩ B) ×ˢ (Sᶜ ∩ B)) ((S ∩ C) ×ˢ (Sᶜ ∩ C)) := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_product, mem_inter] at h1 h2
    exact disjoint_left.1 hBC h1.1.2 h2.1.2
  unfold badIn
  rw [hset, card_union_of_disjoint hdis, card_product, card_product]

/-- A part and its complement split each cherry of two taxa. -/
theorem card_inter_add_card_compl_inter (S D : Finset V) :
    (S ∩ D).card + (Sᶜ ∩ D).card = D.card := by
  rw [← card_union_of_disjoint (disjoint_left.2 fun x h1 h2 =>
    (mem_compl.1 (mem_inter.1 h2).1) (mem_inter.1 h1).1)]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

omit [Fintype V] in
/-- The four cases, read on the numbers `|S ∩ B|` and `|S ∩ C|` of taxa of the two cherries in
`S`. -/
theorem cases_of_val {q : QuartetTree V} {B C : Finset V} (hq : q.val = {B, C}) (hB : B.card = 2)
    (hC : C.card = 2) (hBC : Disjoint B C) (S : Finset V) :
    (Satisfies S q ↔ ((S ∩ B).card = 2 ∧ (S ∩ C).card = 0) ∨ ((S ∩ B).card = 0 ∧ (S ∩ C).card = 2)) ∧
      (Violates S q ↔ (S ∩ B).card = 1 ∧ (S ∩ C).card = 1) ∧
      (Defers S q ↔ (S ∩ B).card + (S ∩ C).card = 1 ∨ (S ∩ B).card + (S ∩ C).card = 3) ∧
      (IsUnaffectedBy S q ↔ (S ∩ B).card + (S ∩ C).card = 0 ∨
        (S ∩ B).card + (S ∩ C).card = 4) := by
  have hBne : B ≠ C := by
    rintro rfl
    rw [disjoint_self_iff_empty] at hBC
    simp [hBC] at hB
  have htaxa := taxa_eq_of_val hq
  have hcard : (S ∩ q.taxa).card = (S ∩ B).card + (S ∩ C).card := by
    rw [htaxa, inter_union_distrib_left,
      card_union_of_disjoint (disjoint_left.2 fun x h1 h2 =>
        disjoint_left.1 hBC (mem_inter.1 h1).2 (mem_inter.1 h2).2)]
  have hsubB := card_le_card (inter_subset_right (s₁ := S) (s₂ := B))
  have hsubC := card_le_card (inter_subset_right (s₁ := S) (s₂ := C))
  -- `S ∩ (B ∪ C)` is a cherry exactly when it contains it and misses the other.
  have heqB : S ∩ q.taxa = B ↔ (S ∩ B).card = 2 ∧ (S ∩ C).card = 0 := by
    rw [htaxa]
    constructor
    · intro h
      have h1 : S ∩ B = B := by
        apply subset_antisymm inter_subset_right
        intro x hx
        have : x ∈ S ∩ (B ∪ C) := by rw [h]; exact hx
        exact mem_inter.2 ⟨(mem_inter.1 this).1, hx⟩
      have h2 : S ∩ C = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have : x ∈ S ∩ (B ∪ C) := mem_inter.2 ⟨(mem_inter.1 hx).1, mem_union_right _ (mem_inter.1 hx).2⟩
        rw [h] at this
        exact disjoint_left.1 hBC this (mem_inter.1 hx).2
      rw [h1, h2, hB, card_empty]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have hSB : S ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by rw [h1, hB])
      have hSC : S ∩ C = ∅ := card_eq_zero.1 h2
      rw [inter_union_distrib_left, hSB, hSC, union_empty]
  have heqC : S ∩ q.taxa = C ↔ (S ∩ B).card = 0 ∧ (S ∩ C).card = 2 := by
    have hq' : q.val = {C, B} := by rw [hq, pair_comm]
    have htaxa' : q.taxa = C ∪ B := taxa_eq_of_val hq'
    rw [htaxa']
    constructor
    · intro h
      have h1 : S ∩ C = C := by
        apply subset_antisymm inter_subset_right
        intro x hx
        have : x ∈ S ∩ (C ∪ B) := by rw [h]; exact hx
        exact mem_inter.2 ⟨(mem_inter.1 this).1, hx⟩
      have h2 : S ∩ B = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have : x ∈ S ∩ (C ∪ B) := mem_inter.2 ⟨(mem_inter.1 hx).1, mem_union_right _ (mem_inter.1 hx).2⟩
        rw [h] at this
        exact disjoint_left.1 hBC (mem_inter.1 hx).2 this
      rw [h1, h2, hC, card_empty]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have hSC : S ∩ C = C := eq_of_subset_of_card_le inter_subset_right (by rw [h2, hC])
      have hSB : S ∩ B = ∅ := card_eq_zero.1 h1
      rw [inter_union_distrib_left, hSB, hSC, union_empty]
  have hsat : Satisfies S q ↔ ((S ∩ B).card = 2 ∧ (S ∩ C).card = 0) ∨
      ((S ∩ B).card = 0 ∧ (S ∩ C).card = 2) := by
    unfold Satisfies
    rw [hq, mem_insert, mem_singleton, heqB, heqC]
  refine ⟨hsat, ?_, ?_, ?_⟩
  · show (S ∩ q.taxa).card = 2 ∧ ¬ Satisfies S q ↔ _
    rw [hsat, hcard]
    omega
  · show (S ∩ q.taxa).card = 1 ∨ (S ∩ q.taxa).card = 3 ↔ _
    rw [hcard]
  · show (S ∩ q.taxa).card = 0 ∨ (S ∩ q.taxa).card = 4 ↔ _
    rw [hcard]

omit [Fintype V] in
/-- The taxa of a pair in a set. -/
theorem card_inter_pair (S : Finset V) {a b : V} (hab : a ≠ b) :
    (S ∩ {a, b}).card = (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rw [inter_eq_right.2 (insert_subset_iff.2 ⟨ha, singleton_subset_iff.2 hb⟩), card_pair hab]
    simp [ha, hb]
  · rw [show S ∩ {a, b} = {a} by ext x; simp only [mem_inter, mem_insert, mem_singleton]; grind]
    simp [ha, hb]
  · rw [show S ∩ {a, b} = {b} by ext x; simp only [mem_inter, mem_insert, mem_singleton]; grind]
    simp [ha, hb]
  · rw [show S ∩ {a, b} = ∅ by ext x; simp only [mem_inter, mem_insert, mem_singleton,
      notMem_empty, iff_false]; grind]
    simp [ha, hb]

/-- The four cases of `ab|cd`, read on the memberships of `a, b, c, d`. -/
theorem cases_quartetTree_mem (S : Finset V) {a b c d : V} (h : ({a, b, c, d} : Finset V).card = 4) :
    (Satisfies S (quartetTree a b c d h) ↔ Satisfied S a b c d) ∧
      (Violates S (quartetTree a b c d h) ↔ Violated S a b c d) ∧
      (Defers S (quartetTree a b c d h) ↔ Deferred S a b c d) ∧
      (IsUnaffectedBy S (quartetTree a b c d h) ↔ Unaffected S a b c d) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
  have hq : (quartetTree a b c d h).val = {{a, b}, {c, d}} := quartetTree_val a b c d h
  have hBC : Disjoint ({a, b} : Finset V) {c, d} := by
    simp [disjoint_left, hac, had, hbc, hbd]
  obtain ⟨hsat, hvio, hdef, hun⟩ :=
    cases_of_val hq (card_pair hab) (card_pair hcd) hBC S
  rw [hsat, hvio, hdef, hun, card_inter_pair S hab, card_inter_pair S hcd]
  have hcount : ∀ F : Finset V, (({a, b, c, d} : Finset V) ∩ F).card =
      (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) + (if c ∈ F then 1 else 0) +
        (if d ∈ F then 1 else 0) := by
    intro F
    rw [← filter_mem_eq_inter, card_filter, sum_insert (by simp [hab, hac, had]),
      sum_insert (by simp [hbc, hbd]), sum_insert (by simp [hcd]), sum_singleton]
    ring
  unfold Satisfied Violated Deferred Unaffected
  rw [hcount, hcount]
  simp only [mem_compl]
  by_cases hA : a ∈ S <;> by_cases hB : b ∈ S <;> by_cases hC : c ∈ S <;> by_cases hD : d ∈ S <;>
    simp [hA, hB, hC, hD]

/-- The paper's satisfied quartet is `Phylogenetics.Amalgamation.Satisfied` for every way of
writing the quartet tree. -/
theorem satisfies_quartetTree_iff (S : Finset V) {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    Satisfies S (quartetTree a b c d h) ↔ Satisfied S a b c d := by
  exact (cases_quartetTree_mem S h).1

/-- The paper's violated quartet is `Phylogenetics.Amalgamation.Violated`. -/
theorem violates_quartetTree_iff (S : Finset V) {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    Violates S (quartetTree a b c d h) ↔ Violated S a b c d := by
  exact (cases_quartetTree_mem S h).2.1

/-- The paper's deferred quartet is `Phylogenetics.Amalgamation.Deferred`. -/
theorem defers_quartetTree_iff (S : Finset V) {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    Defers S (quartetTree a b c d h) ↔ Deferred S a b c d := by
  exact (cases_quartetTree_mem S h).2.2.1

/-- The paper's unaffected quartet is `Phylogenetics.Amalgamation.Unaffected`. -/
theorem isUnaffectedBy_quartetTree_iff (S : Finset V) {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    IsUnaffectedBy S (quartetTree a b c d h) ↔ Unaffected S a b c d := by
  exact (cases_quartetTree_mem S h).2.2.2

omit [Fintype V] in
/-- `def:cases`: a quartet tree is in exactly one of the four cases. -/
theorem cases_quartetTree (S : Finset V) (q : QuartetTree V) :
    (Satisfies S q ∨ Violates S q ∨ Defers S q ∨ IsUnaffectedBy S q) ∧
      ¬ (Satisfies S q ∧ Violates S q) ∧ ¬ (Satisfies S q ∧ Defers S q) ∧
      ¬ (Satisfies S q ∧ IsUnaffectedBy S q) ∧ ¬ (Violates S q ∧ Defers S q) ∧
      ¬ (Violates S q ∧ IsUnaffectedBy S q) ∧ ¬ (Defers S q ∧ IsUnaffectedBy S q) := by
  obtain ⟨B, C, hq, hB, hC, hBC, -⟩ := q.exists_eq_pair
  obtain ⟨hsat, hvio, hdef, hun⟩ := cases_of_val hq hB hC hBC S
  have hb := card_le_card (inter_subset_right (s₁ := S) (s₂ := B))
  have hc := card_le_card (inter_subset_right (s₁ := S) (s₂ := C))
  rw [hsat, hvio, hdef, hun]
  omega

/-- The arithmetic of a deferred quartet tree: `a`, `b` taxa of the two cherries in `S`, `a'`, `b'` out
of it, three in one part. -/
theorem deferred_counts {a b a' b' : ℕ} (ha : a + a' = 2) (hb : b + b' = 2)
    (h : a + b = 1 ∨ a + b = 3) : a * b' + b * a' = 2 ∧ a * a' + b * b' = 1 := by
  have ha2 : a ≤ 2 := by omega
  have hb2 : b ≤ 2 := by omega
  obtain rfl : a' = 2 - a := by omega
  obtain rfl : b' = 2 - b := by omega
  interval_cases a <;> interval_cases b <;> omega

/-! ### Observation 1 -/

/-- **Observation 1** (`obs:1`). For an affected quartet tree `q`: `q` contributes four good edges
to the cut if it is satisfied; two good edges and one bad edge if it is deferred; two good edges and
two bad edges if it is violated. -/
theorem observation1 (S : Finset V) (q : QuartetTree V) :
    (Satisfies S q → goodIn q S = 4 ∧ badIn q S = 0) ∧
      (Defers S q → goodIn q S = 2 ∧ badIn q S = 1) ∧
      (Violates S q → goodIn q S = 2 ∧ badIn q S = 2) := by
  obtain ⟨B, C, hq, hB, hC, hBC, -⟩ := q.exists_eq_pair
  obtain ⟨hsat, hvio, hdef, -⟩ := cases_of_val hq hB hC hBC S
  rw [goodIn_eq_of_val hq hBC, badIn_eq_of_val hq hB hC hBC]
  have hcB := card_inter_add_card_compl_inter S B
  have hcC := card_inter_add_card_compl_inter S C
  rw [hB] at hcB
  rw [hC] at hcC
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hsat.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : (Sᶜ ∩ B).card = 0 := by omega
      have h4 : (Sᶜ ∩ C).card = 2 := by omega
      rw [h1, h2, h3, h4]
      exact ⟨rfl, rfl⟩
    · have h3 : (Sᶜ ∩ B).card = 2 := by omega
      have h4 : (Sᶜ ∩ C).card = 0 := by omega
      rw [h1, h2, h3, h4]
      exact ⟨rfl, rfl⟩
  · exact deferred_counts hcB hcC (hdef.1 h)
  · obtain ⟨h1, h2⟩ := hvio.1 h
    have h3 : (Sᶜ ∩ B).card = 1 := by omega
    have h4 : (Sᶜ ∩ C).card = 1 := by omega
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

/-- An unaffected quartet tree contributes no edge to the cut. -/
theorem goodIn_badIn_of_isUnaffectedBy {S : Finset V} {q : QuartetTree V}
    (h : IsUnaffectedBy S q) : goodIn q S = 0 ∧ badIn q S = 0 := by
  obtain ⟨B, C, hq, hB, hC, hBC, -⟩ := q.exists_eq_pair
  obtain ⟨-, -, -, hun⟩ := cases_of_val hq hB hC hBC S
  rw [goodIn_eq_of_val hq hBC, badIn_eq_of_val hq hB hC hBC]
  have hcB := card_inter_add_card_compl_inter S B
  have hcC := card_inter_add_card_compl_inter S C
  rw [hB] at hcB
  rw [hC] at hcC
  rcases hun.1 h with h0 | h4
  · have h1 : (S ∩ B).card = 0 := by omega
    have h2 : (S ∩ C).card = 0 := by omega
    rw [h1, h2]
    simp
  · have h1 : (Sᶜ ∩ B).card = 0 := by
      have := card_le_card (inter_subset_right (s₁ := S) (s₂ := B))
      have := card_le_card (inter_subset_right (s₁ := S) (s₂ := C))
      omega
    have h2 : (Sᶜ ∩ C).card = 0 := by
      have := card_le_card (inter_subset_right (s₁ := S) (s₂ := B))
      have := card_le_card (inter_subset_right (s₁ := S) (s₂ := C))
      omega
    rw [h1, h2]
    simp

/-- The good edges of one quartet tree in a cut, case by case (Observation 1). -/
theorem goodIn_eq_ite (S : Finset V) (q : QuartetTree V) :
    goodIn q S = (if Satisfies S q then 4 else 0) + (if Defers S q then 2 else 0) +
      (if Violates S q then 2 else 0) := by
  obtain ⟨hcov, h1, h2, h3, h4, h5, h6⟩ := cases_quartetTree S q
  obtain ⟨hs, hd, hv⟩ := observation1 S q
  rcases hcov with h | h | h | h
  · rw [ite_eq_left h, ite_eq_right fun h' => h2 ⟨h, h'⟩, ite_eq_right fun h' => h1 ⟨h, h'⟩, (hs h).1]
  · rw [ite_eq_right fun h' => h1 ⟨h', h⟩, ite_eq_right fun h' => h4 ⟨h, h'⟩, ite_eq_left h, (hv h).1]
  · rw [ite_eq_right fun h' => h2 ⟨h', h⟩, ite_eq_left h, ite_eq_right fun h' => h4 ⟨h', h⟩, (hd h).1]
  · rw [ite_eq_right fun h' => h3 ⟨h', h⟩, ite_eq_right fun h' => h6 ⟨h', h⟩, ite_eq_right fun h' => h5 ⟨h', h⟩,
      (goodIn_badIn_of_isUnaffectedBy h).1]

/-- The bad edges of one quartet tree in a cut, case by case (Observation 1). -/
theorem badIn_eq_ite (S : Finset V) (q : QuartetTree V) :
    badIn q S = (if Defers S q then 1 else 0) + (if Violates S q then 2 else 0) := by
  obtain ⟨hcov, h1, h2, h3, h4, h5, h6⟩ := cases_quartetTree S q
  obtain ⟨hs, hd, hv⟩ := observation1 S q
  rcases hcov with h | h | h | h
  · rw [ite_eq_right fun h' => h2 ⟨h, h'⟩, ite_eq_right fun h' => h1 ⟨h, h'⟩, (hs h).2]
  · rw [ite_eq_right fun h' => h4 ⟨h, h'⟩, ite_eq_left h, (hv h).2]
  · rw [ite_eq_left h, ite_eq_right fun h' => h4 ⟨h', h⟩, (hd h).2]
  · rw [ite_eq_right fun h' => h6 ⟨h', h⟩, ite_eq_right fun h' => h5 ⟨h', h⟩,
      (goodIn_badIn_of_isUnaffectedBy h).2]

/-- `obs:1:sum`: "The above observation links between the number of quartets
satisfied/violated/deferred and the number of good/bad edges in the cut": the cut has
`4 s + 2 d + 2 v` good edges for `s` satisfied, `d` deferred and `v` violated quartet trees. -/
theorem good_eq (Q : Finset (QuartetTree V)) (S : Finset V) :
    good Q S = 4 * (Q.filter (Satisfies S)).card + 2 * (Q.filter (Defers S)).card +
      2 * (Q.filter (Violates S)).card := by
  simp only [good, goodIn_eq_ite, sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    smul_eq_mul]
  ring

/-- `obs:1:sum`: the cut has `d + 2 v` bad edges. -/
theorem bad_eq (Q : Finset (QuartetTree V)) (S : Finset V) :
    bad Q S = (Q.filter (Defers S)).card + 2 * (Q.filter (Violates S)).card := by
  simp only [bad, badIn_eq_ite, sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    smul_eq_mul]
  ring

/-! ### Eq. 1: the objective of a cut, and MaxCut -/

/-- The weight of the cut `S` for the edge weights `W` (`def:graph`): the sum over the edges with one
end in each part. -/
def cutWeight (W : V → V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, ∑ y ∈ Sᶜ, W x y

/-- `S` is a maximum cut for the edge weights `W` (`def:graph`). -/
def IsMaxCut (W : V → V → ℝ) (S : Finset V) : Prop := ∀ S', cutWeight W S' ≤ cutWeight W S

/-- The weights of `G(Q)` for the ratio `α`: good edges weigh `1`, bad edges `-α`. -/
def weights (Q : Finset (QuartetTree V)) (α : ℝ) (x y : V) : ℝ :=
  goodEdge (qWeight Q) x y - α * badEdge (qWeight Q) x y

/-- **Eq. 1** (`eq:1`): the objective `∑_{good e} δ_{C,e} - α ∑_{bad e} δ_{C,e}` of the cut `S`. -/
def objective (Q : Finset (QuartetTree V)) (α : ℝ) (S : Finset V) : ℝ :=
  (good Q S : ℝ) - α * bad Q S

/-- The weight of a cut of `G(Q)` is its objective (Eq. 1). -/
theorem cutWeight_weights (Q : Finset (QuartetTree V)) (α : ℝ) (S : Finset V) :
    cutWeight (weights Q α) S = objective Q α S := by
  unfold cutWeight weights objective
  rw [good_eq_sum_goodEdge, bad_eq_sum_badEdge, mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]

/-- `eq:1:maxcut`: "Solving (1) is equivalent to finding a maximum cut (solving MaxCut) in a graph in
which good edges have unitary weight and bad edges, weight `-α`." The objective is
`Phylogenetics.Amalgamation.cutObjective` of `G(Q)`, and a cut maximizes it exactly when it is a
maximum cut for these weights. -/
theorem eq1_maxCut (Q : Finset (QuartetTree V)) (α : ℝ) (S : Finset V) :
    objective Q α S = cutObjective (goodEdge (qWeight Q)) (badEdge (qWeight Q)) α S ∧
      (IsMaxCut (weights Q α) S ↔ ∀ S', objective Q α S' ≤ objective Q α S) := by
  refine ⟨?_, ?_⟩
  · rw [← cutWeight_weights]
    rfl
  · unfold IsMaxCut
    simp only [cutWeight_weights]

/-- The empty cut weighs `0`. -/
theorem cutWeight_empty (W : V → V → ℝ) : cutWeight W ∅ = 0 := by
  simp [cutWeight]

end Qmc
