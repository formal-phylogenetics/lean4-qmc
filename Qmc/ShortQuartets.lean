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

/-- `fig:10:short`: the three quartet trees of Fig. 10b are short for the edges `{1,2} | {3,4,5,6}`,
`{1,2,3} | {4,5,6}` and `{1,2,3,4} | {5,6}` of the tree of Fig. 10a. -/
theorem fig10_short :
    IsShortFor tree6a {0, 1} (quartetTree 0 1 2 3 (by decide)) ∧
      IsShortFor tree6a {0, 1, 2} (quartetTree 1 2 3 4 (by decide)) ∧
      IsShortFor tree6a {0, 1, 2, 3} (quartetTree 2 3 4 5 (by decide)) := by
  sorry

/-- `fig:10:short`, against "(b) the three short quartets it induces": the middle edge
`{1,2,3} | {4,5,6}` has four short quartets, 13|45, 13|46, 23|45 and 23|46, since the subtrees
`{1,2}` and `{5,6}` have two closest taxa each. -/
theorem fig10_short_middle :
    univ.filter (IsShortFor tree6a {0, 1, 2}) =
      {quartetTree 0 2 3 4 (by decide), quartetTree 0 2 3 5 (by decide),
        quartetTree 1 2 3 4 (by decide), quartetTree 1 2 3 5 (by decide)} := by
  sorry

/-- `fig:10:edges`: "every edge in the tree satisfies one quartet and defers another": every internal
split of the tree satisfies exactly one of the three quartet trees and defers another; the middle
split `{1,2,3} | {4,5,6}` defers the other two. -/
theorem fig10_edges :
    (∀ A ∈ internalSides tree6a, (q10.filter (Satisfies A)).card = 1 ∧
      1 ≤ (q10.filter (Defers A)).card) ∧
      (q10.filter (Defers ({0, 1, 2} : Finset (Fin 6)))).card = 2 := by
  sorry

/-- `fig:10:gain`: "the cut `{{1,2,5,6},{3,4}}` gives a gain of `2ε` versus `ε` by any real split of
the tree", counting `ε` for each satisfied quartet tree: it satisfies 12|34 and 34|56, and every split
of the tree satisfies one. It also violates 23|45, which the comparison leaves out. -/
theorem fig10_gain :
    (q10.filter (Satisfies ({2, 3} : Finset (Fin 6)))).card = 2 ∧
      Violates {2, 3} (quartetTree 1 2 3 4 (by decide)) ∧
      ∀ A ∈ internalSides tree6a, (q10.filter (Satisfies A)).card = 1 := by
  sorry

/-- `fig:10:maxcut`: "A MaxCut will put {3,4} in one part and {1,2,5,6} in another as it yields a
better cut than any cut induced by a tree edge": for the weights of every `α` with `0 < α < 4`, the cut
`{3,4} | {1,2,5,6}` is the only maximum cut, and weighs more than every split of the tree. -/
theorem fig10_maxCut {α : ℝ} (hα : 0 < α) (hα4 : α < 4) :
    IsMaxCut (weights q10 α) {2, 3} ∧
      (∀ S, IsMaxCut (weights q10 α) S → S = {2, 3} ∨ S = {2, 3}ᶜ) ∧
      ∀ A ∈ internalSides tree6a, cutWeight (weights q10 α) A < cutWeight (weights q10 α) {2, 3} := by
  sorry

/-- `fig:10:maxcut`, at `α = 4` and beyond: the cut `{3,4} | {1,2,5,6}` is no longer better than the
splits of the tree. -/
theorem fig10_maxCut_four {α : ℝ} (hα : 4 ≤ α) :
    cutWeight (weights q10 α) {2, 3} ≤ cutWeight (weights q10 α) {0, 1} := by
  sorry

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
  sorry

/-- `s2.6:naive-pmc`, at a coarse precision: for `ε ≥ 2`, some exact MaxCut makes Parametric MaxCut
return the cut `{3,4} | {1,2,5,6}` on Fig. 10. At `α = 4` this cut ties with the splits of the tree,
and at `α = 6` the splits of the tree tie with the empty cut; the MaxCut that prefers `{3,4}` when it
is a maximum cut, and the empty cut otherwise when no cut weighs more than `0`, returns `{3,4}` at
`α = 2, 4` and the empty cut at `α = 6, 8`. -/
theorem fig10_pmc_coarse :
    ∃ maxCut : (Fin 6 → Fin 6 → ℝ) → Finset (Fin 6), (∀ W, IsMaxCut W (maxCut W)) ∧
      ∀ ε : ℝ, 2 ≤ ε → (pmc q10 maxCut ε).1 = some {2, 3} := by
  sorry

end Qmc.Examples
