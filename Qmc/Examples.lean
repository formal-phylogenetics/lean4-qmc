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
def splitTree (A : Finset (Finset V)) : Finset (Finset V) := starTree V ∪ A ∪ A.image compl

/-! ### Figs. 2, 4, 5 -/

/-- The quartet trees of Figs. 2, 4 and 5: 12|34 and 13|45. -/
def q4 : Finset (QuartetTree (Fin 5)) :=
  {quartetTree 0 1 2 3 (by decide), quartetTree 0 2 3 4 (by decide)}

/-- The tree of Fig. 2a: the cherries `{1,2}` and `{4,5}`, with `3` between them. -/
def tree2 : Finset (Finset (Fin 5)) := splitTree {{0, 1}, {0, 1, 2}}

/-- `fig:2`: the tree of Fig. 2a is an unrooted tree on five taxa, and it satisfies the two quartet
trees of Fig. 2b, which it induces. -/
theorem fig2 : IsUnrootedTree tree2 ∧ ∀ q ∈ q4, Displays tree2 q := by
  sorry

/-- `s2.2:multi`: "between two nodes in `G(Q)` there can be good and bad edges simultaneously,
originated from different quartets. For example, in Fig. 4 there are one good edge and one bad edge
between nodes 1 and 3 originated from quartets ((1,2),(3,4)) and ((1,3),(4,5)), respectively." -/
theorem fig4_multi : goodEdge (qWeight q4) 0 2 = 1 ∧ badEdge (qWeight q4) 0 2 = 1 := by
  sorry

/-- `fig:4`: "A cut separating {1,2,5} from {3,4}, therefore, satisfies quartet ((1,2),(3,4)) but
violates ((1,3),(4,5)), and hence contains six good and two bad edges." -/
theorem fig4_cut :
    Satisfies {0, 1, 4} (quartetTree 0 1 2 3 (by decide)) ∧
      Violates {0, 1, 4} (quartetTree 0 2 3 4 (by decide)) ∧
      good q4 {0, 1, 4} = 6 ∧ bad q4 {0, 1, 4} = 2 := by
  sorry

/-- `obs:4:ex`: "in Fig. 4, the cut ({1}, V ∖ {1}) has two bad and four good edges, the cut
({2}, V ∖ {2}) has one bad and two good edges". -/
theorem fig4_singletons : good q4 {0} = 4 ∧ bad q4 {0} = 2 ∧ good q4 {1} = 2 ∧ bad q4 {1} = 1 := by
  sorry

/-- `fig:5`: "points 1 and 2 are positioned nearby as well as points 4 and 5 as they are separated by
bad edges only", and "the hyperplane separates {1,2,3} from {4,5} which is indeed a split in the tree
induced by these two quartet trees (see Fig. 2)". -/
theorem fig5 :
    goodEdge (qWeight q4) 0 1 = 0 ∧ badEdge (qWeight q4) 0 1 = 1 ∧
      goodEdge (qWeight q4) 3 4 = 0 ∧ badEdge (qWeight q4) 3 4 = 1 ∧ ({0, 1, 2} : Finset (Fin 5)) ∈ tree2 := by
  sorry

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
  sorry

/-- The tree of Fig. 6a is the only unrooted tree on six taxa that satisfies the three quartet trees
12|34, 13|45 and 34|56. -/
theorem eq_tree6a {T : Finset (Finset (Fin 6))} (hT : IsUnrootedTree T)
    (hd : ∀ q ∈ q6, Displays T q) : T = tree6a := by
  sorry

/-- `s2.5:fig8`: the first split of Fig. 8, `{1,2} | {3,4,5,6}`, the one that misleads the naive
algorithm, is consistent with the quartet trees; it satisfies 12|34, and passes 13|45 to the
subproblem on `{3,4,5,6}` as `((x,3),(4,5))`. -/
theorem fig8_first_split :
    SplitConsistent q6 {0, 1} ∧ Satisfies {0, 1} (quartetTree 0 1 2 3 (by decide)) ∧
      Defers {0, 1} (quartetTree 0 2 3 4 (by decide)) := by
  sorry

/-- `fig:7`: "The two subtrees are joined by removing the two artificial nodes and connecting their
corresponding two pendant edges": the tree `((1,2),(3,x₁))` on `{1,2,3}` with `x₁`, and the tree
`((4,x₂),(5,6))` on `{4,5,6}` with `x₂`, joined at `x₁` and `x₂`, give the tree of Fig. 7b, which is
that of Fig. 6a. -/
theorem fig7 :
    conquer ({0, 1, 2} : Finset (Fin 6))
        (splitTree {{some ⟨0, by decide⟩, some ⟨1, by decide⟩}})
        (splitTree {{some ⟨3, by decide⟩, none}}) = tree6a := by
  sorry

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
  sorry

/-- `s2.5:fig8`: "We illustrate how the algorithm handles the same set of quartets and the same
problematic order of splits": QMC, with a divide step that returns at every step a split consistent
with the quartets of that step (the first being `{1,2} | {3,4,5,6}`), returns the tree of
Fig. 6a. -/
theorem fig8 (divide : Divide) (hfirst : divide q6 = some {0, 1})
    (hsteps : EveryStep divide SplitConsistent (Fin 6) q6) : qmc divide q6 = some tree6a := by
  sorry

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
  sorry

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
  sorry

/-- `obs:7:false`: Observation 7 fails for `ε ≥ 1`. On the three quartet trees on four taxa every cut
has ratio 2, so that `ρ* = 2`, and at `α = 2` every cut weighs `0`: an exact MaxCut may return the
empty cut. Then `b_u = 2`, `b_l = 1`, step 6 never runs for `ε ≥ 1`, and no cut is returned. -/
theorem observation7_false :
    ratioStar q3 = some 2 ∧ (∀ W : Fin 4 → Fin 4 → ℝ, IsMaxCut W (emptyFirstMaxCut W)) ∧
      ∀ ε : ℝ, 1 ≤ ε → (pmc q3 emptyFirstMaxCut ε).1 = none := by
  sorry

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
  sorry

end Qmc.Examples
