module

public import Qmc.Basic.Combinatorics.SimpleGraph.Parsimony
public import Phylogenetics.Tree.SplitsEquivalence
public import Phylogenetics.Tree.Splits
public import Mathlib.Combinatorics.SimpleGraph.Star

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

omit [Fintype W] [DecidableEq W] in
/-- Along a walk between two vertices of different states, some edge has ends of different
states. -/
theorem exists_adj_ne_of_reachable {G : SimpleGraph W} {f : W → Bool} {u v : W}
    (h : G.Reachable u v) (hf : f u ≠ f v) : ∃ a b, G.Adj a b ∧ f a ≠ f b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd rfl hf
  | @cons a b c hab p ih =>
    by_cases hab' : f a = f b
    · exact ih fun h => hf (hab'.trans h)
    · exact ⟨a, b, hab, hab'⟩

/-- The cherry that MRP codes `0` is a cherry of the quartet tree. -/
theorem mrpCherry_mem (q : QuartetTree X) : mrpCherry q ∈ q.val := by
  obtain ⟨B, C, hs, -⟩ := q.exists_eq_pair
  exact Classical.epsilon_spec (p := fun B => B ∈ q.val) ⟨B, by simp [hs]⟩

omit [Fintype W] [DecidableEq W] in
/-- An assignment extends the character of `q` exactly when, on the taxa of `q`, it gives the state
`0` to the cherry `mrpCherry q` and `1` to the other cherry. -/
theorem extends_mrpCharacter_iff {φ : X → W} {q : QuartetTree X} {f : W → Bool} :
    SimpleGraph.Extends φ (mrpCharacter q) f ↔
      ∀ x ∈ q.taxa, (f (φ x) = false ↔ x ∈ mrpCherry q) := by
  have hsub := q.subset_taxa (mrpCherry_mem q)
  constructor
  · intro hf x hx
    by_cases h : x ∈ mrpCherry q
    · simp [h, hf x false (by simp [mrpCharacter, h])]
    · simp [h, hf x true (by simp [mrpCharacter, h, hx])]
  · intro hf x b hb
    unfold mrpCharacter at hb
    split_ifs at hb with h h'
    · cases hb
      exact (hf x (hsub h)).2 h
    · cases hb
      simpa [h] using hf x h'

/-- The character of a quartet tree has a taxon in the state `0` and a taxon in the state `1`. -/
theorem exists_mrpCharacter_eq (q : QuartetTree X) :
    ∃ a c, mrpCharacter q a = some false ∧ mrpCharacter q c = some true := by
  have h0 := mrpCherry_mem q
  have h1 := q.sdiff_mem h0
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (mrpCherry q).card by rw [q.card_of_mem h0]; norm_num)
  obtain ⟨c, hc⟩ := card_pos.1
    (show 0 < (q.taxa \ mrpCherry q).card by rw [q.card_of_mem h1]; norm_num)
  rw [mem_sdiff] at hc
  exact ⟨a, c, by simp [mrpCharacter, ha], by simp [mrpCharacter, hc.1, hc.2]⟩

omit [DecidableEq W] [DecidableEq X] in
/-- On a connected graph with an injective labelling, a character with a taxon in each state has
parsimony score at least `1`. -/
theorem one_le_parsimonyScore {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    (hT : T.Connected) (hφ : Function.Injective φ) {χ : X → Option Bool} {a c : X}
    (ha : χ a = some false) (hc : χ c = some true) : 1 ≤ T.parsimonyScore φ χ := by
  obtain ⟨f, hf, hfs⟩ := SimpleGraph.exists_parsimonyScore (G := T) hφ χ
  obtain ⟨u, v, huv, hne⟩ := exists_adj_ne_of_reachable (hT.preconnected (φ a) (φ c))
    (f := f) (by rw [hf a false ha, hf c true hc]; decide)
  rw [← hfs]
  exact SimpleGraph.one_le_changes huv hne

/-- The parsimony score of the character of a quartet tree is at most `2`: the state `1` on the two
leaves of the cherry coded `1` and `0` elsewhere changes only on their pendant edges. -/
theorem parsimonyScore_mrpCharacter_le_two {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    (hT : IsPhylogeneticTree T φ) (q : QuartetTree X) :
    T.parsimonyScore φ (mrpCharacter q) ≤ 2 := by
  have h0 := mrpCherry_mem q
  obtain ⟨c, d, hcd, he⟩ := card_eq_two.1 (q.card_of_mem (q.sdiff_mem h0))
  let f : W → Bool := fun w => decide (w = φ c ∨ w = φ d)
  have hf : SimpleGraph.Extends φ (mrpCharacter q) f := by
    refine extends_mrpCharacter_iff.2 fun x hx => ?_
    have h' : x ∈ q.taxa \ mrpCherry q ↔ x = c ∨ x = d := by rw [he]; simp
    simp only [f, decide_eq_false_iff_not, hT.injective.eq_iff]
    rw [← h', mem_sdiff]
    tauto
  refine (SimpleGraph.parsimonyScore_le hf).trans <| (SimpleGraph.changes_le_card
    (S := T.incidenceFinset (φ c) ∪ T.incidenceFinset (φ d)) fun a b hab hne => ?_).trans ?_
  · rw [mem_union, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.mk'_mem_incidenceSet_iff, SimpleGraph.mk'_mem_incidenceSet_iff]
    by_contra h
    simp only [hab, true_and, not_or] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact hne (by simp [f, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4])
  · refine (card_union_le _ _).trans ?_
    rw [SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.card_incidenceFinset_eq_degree,
      hT.degree_eq_one, hT.degree_eq_one]

/-- When `T` satisfies the quartet tree, the parsimony score of its character is at most `1`: each
vertex takes the state of the cherry on its side of the edge whose split traces a cherry, and only
that edge changes. -/
theorem parsimonyScore_mrpCharacter_le_one {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    {q : QuartetTree X} (hs : SatisfiesQuartet T φ q) :
    T.parsimonyScore φ (mrpCharacter q) ≤ 1 := by
  obtain ⟨U, ⟨e, he, x₀, rfl⟩, B, hB, hU⟩ := hs
  have h0 := mrpCherry_mem q
  let f : W → Bool := fun w => decide ((T.deleteEdges {e}).Reachable (φ x₀) w ↔ B ≠ mrpCherry q)
  have hf : SimpleGraph.Extends φ (mrpCharacter q) f := by
    refine extends_mrpCharacter_iff.2 fun x hx => ?_
    have hx' : (T.deleteEdges {e}).Reachable (φ x₀) (φ x) ↔ x ∈ B := hU x hx
    simp only [f, decide_eq_false_iff_not, hx']
    by_cases hB0 : B = mrpCherry q
    · subst hB0
      simp
    · have hB1 : B = q.taxa \ mrpCherry q := by
        have := q.eq_pair_of_mem h0 ▸ hB
        simpa [hB0] using this
      simp only [ne_eq, hB0, not_false_eq_true, iff_true]
      rw [hB1, mem_sdiff]
      tauto
  refine (SimpleGraph.parsimonyScore_le hf).trans <|
    (SimpleGraph.changes_le_card (S := {e}) fun a b hab hne => ?_).trans (card_singleton e).le
  rw [mem_singleton]
  by_contra h
  have hadj := (deleteEdges_adj_of_ne hab h).reachable
  have hiff : (T.deleteEdges {e}).Reachable (φ x₀) a ↔ (T.deleteEdges {e}).Reachable (φ x₀) b :=
    ⟨fun h' => h'.trans hadj, fun h' => h'.trans hadj.symm⟩
  exact hne (by simp only [f, hiff])

omit [DecidableEq W] in
/-- When the parsimony score of the character of a quartet tree is at most `1`, `T` satisfies the
quartet tree: the one edge whose ends have different states separates the cherry coded `0` from the
cherry coded `1`, and the side of that edge traces a cherry. -/
theorem satisfiesQuartet_of_parsimonyScore_le_one {T : SimpleGraph W} [DecidableRel T.Adj]
    {φ : X → W} (hT : IsPhylogeneticTree T φ) {q : QuartetTree X}
    (h : T.parsimonyScore φ (mrpCharacter q) ≤ 1) : SatisfiesQuartet T φ q := by
  obtain ⟨f, hf, hfs⟩ := SimpleGraph.exists_parsimonyScore (G := T) hT.injective (mrpCharacter q)
  obtain ⟨a, c, ha, hc⟩ := exists_mrpCharacter_eq q
  have hfa : f (φ a) = false := hf a false ha
  have hfc : f (φ c) = true := hf c true hc
  obtain ⟨u, v, huv, hne⟩ := exists_adj_ne_of_reachable (hT.isTree.1.preconnected (φ a) (φ c))
    (f := f) (by rw [hfa, hfc]; decide)
  have hle : T.changes f ≤ 1 := by rw [hfs]; exact h
  have hconst : ∀ {w w'}, (T.deleteEdges {s(u, v)}).Reachable w w' → f w = f w' := by
    intro w w' hw
    by_contra hne'
    obtain ⟨a', b', hab', hne''⟩ := exists_adj_ne_of_reachable hw hne'
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab'
    exact hab'.2 (SimpleGraph.mk_eq_of_changes_le_one hle hab'.1 hne'' huv hne)
  have he : s(u, v) ∈ T.edgeSet := huv
  have hside : ∀ w, (T.deleteEdges {s(u, v)}).Reachable (φ a) w ↔ f w = false := by
    intro w
    refine ⟨fun hw => (hconst hw).symm.trans hfa, fun hw => ?_⟩
    rcases reachable_of_three hT.isTree he (φ a) (φ c) w with h' | h' | h'
    · have := hconst h'
      rw [hfa, hfc] at this
      exact absurd this (by decide)
    · exact h'
    · have := hconst h'
      rw [hfc, hw] at this
      exact absurd this (by decide)
  exact ⟨edgeSide T φ s(u, v) a, ⟨s(u, v), he, a, rfl⟩, mrpCherry q, mrpCherry_mem q,
    fun x hx => (hside (φ x)).trans (extends_mrpCharacter_iff.1 hf x hx)⟩

/-- **Observation 8** (`obs:8`). Let `T` be a tree over `X` and `M` the matrix of MRP. Then, for every
character `C` of `M` that codes a quartet, the parsimony score of `C` w.r.t. `T` is `1` if the quartet
coded for `C` is satisfied by `T`. Otherwise it is `2`. (The characters of pendant edges have score `1`
on every tree: `parsimonyScore_pendant`.) The paper states it without proof; the proof here is the
standard argument on the edges whose ends differ. -/
theorem observation8 {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    (hT : IsPhylogeneticTree T φ) (q : QuartetTree X) :
    T.parsimonyScore φ (mrpCharacter q) = if SatisfiesQuartet T φ q then 1 else 2 := by
  obtain ⟨a, c, ha, hc⟩ := exists_mrpCharacter_eq q
  have h1 := one_le_parsimonyScore hT.isTree.1 hT.injective ha hc
  split_ifs with hs
  · exact le_antisymm (parsimonyScore_mrpCharacter_le_one hs) h1
  · refine le_antisymm (parsimonyScore_mrpCharacter_le_two hT q) ?_
    by_contra hlt
    exact hs (satisfiesQuartet_of_parsimonyScore_le_one hT (by omega))

/-- A character with a single taxon `x` in the state `0` (`false`) and some taxon in the state `1`,
such as the character of a pendant edge of a quartet tree, has parsimony score `1` on every tree over
`X`: Observation 8 is about the characters of the internal edges, those that code the quartets. -/
theorem parsimonyScore_pendant {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W}
    (hT : IsPhylogeneticTree T φ) {χ : X → Option Bool} {x : X} (hx : χ x = some false)
    (honly : ∀ z, z ≠ x → χ z ≠ some false) (hy : ∃ y, χ y = some true) :
    T.parsimonyScore φ χ = 1 := by
  obtain ⟨y, hy⟩ := hy
  refine le_antisymm ?_ (one_le_parsimonyScore hT.isTree.1 hT.injective hx hy)
  let f : W → Bool := fun w => decide (w ≠ φ x)
  have hf : SimpleGraph.Extends φ χ f := by
    intro z b hz
    cases b
    · have hzx : z = x := by
        by_contra hzx
        exact honly z hzx hz
      simp [f, hzx]
    · have hzx : z ≠ x := by
        rintro rfl
        rw [hx] at hz
        cases hz
      simp [f, hT.injective.ne hzx]
  refine (SimpleGraph.parsimonyScore_le hf).trans <| (SimpleGraph.changes_le_card
    (S := T.incidenceFinset (φ x)) fun a b hab hne => ?_).trans ?_
  · rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
    refine ⟨hab, ?_⟩
    by_contra h
    rw [not_or] at h
    exact hne (by simp [f, Ne.symm h.1, Ne.symm h.2])
  · rw [SimpleGraph.card_incidenceFinset_eq_degree, hT.degree_eq_one]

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
  unfold mrpScore
  rw [card_filter, ← sum_add_distrib, sum_congr rfl fun q _ => show
      T.parsimonyScore φ (mrpCharacter q) + (if SatisfiesQuartet T φ q then 1 else 0) = 2 by
    rw [observation8 hT q]
    split_ifs <;> rfl]
  rw [sum_const, smul_eq_mul, mul_comm]

/-- `obs:8:mrp`: a tree has a lower MRP score than another exactly when it satisfies more quartet
trees: MRP on quartets is maximum quartet consistency. -/
theorem mrpScore_le_iff {W' : Type*} [Fintype W'] [DecidableEq W'] {T : SimpleGraph W}
    [DecidableRel T.Adj] {φ : X → W} {T' : SimpleGraph W'} [DecidableRel T'.Adj] {φ' : X → W'}
    (hT : IsPhylogeneticTree T φ) (hT' : IsPhylogeneticTree T' φ') (Q : Finset (QuartetTree X)) :
    mrpScore T φ Q ≤ mrpScore T' φ' Q ↔
      (Q.filter (SatisfiesQuartet T' φ')).card ≤ (Q.filter (SatisfiesQuartet T φ)).card := by
  have h := mrpScore_eq hT Q
  have h' := mrpScore_eq hT' Q
  omega

/-- A phylogenetic tree over four taxa, the star with its centre unlabelled: the hypotheses of
Observation 8 can be met. -/
theorem isPhylogeneticTree_star :
    IsPhylogeneticTree (SimpleGraph.starGraph (4 : Fin 5)) (Fin.castSucc : Fin 4 → Fin 5) := by
  refine ⟨SimpleGraph.isTree_starGraph _, Fin.castSucc_injective _,
    fun x => SimpleGraph.degree_starGraph_of_ne_center (Fin.castSucc_ne_last x), fun w hw => ?_⟩
  by_cases h : w = 4
  · subst h
    rw [SimpleGraph.degree_starGraph_center] at hw
    simp at hw
  · exact Fin.exists_castSucc_eq.2 h

end Qmc
