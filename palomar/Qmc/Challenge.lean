module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # QMC (Snir, Rao 2010): the statements of record

S. Snir, S. Rao, *Quartets MaxCut: A Divide and Conquer Quartets Algorithm*, IEEE/ACM Trans.
Comput. Biol. Bioinform. 7(4) (2010) 704-718, <https://doi.org/10.1109/TCBB.2008.133>.

The paper's results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace `QmcChallenge`
(formalize-math-paper, Phase 3). This module imports only Lean and Mathlib. The definitions, in the
namespace `Qmc.Model`, are copied from `Qmc/Defs.lean`.

**Conventions.** The taxa are a finite type `V`. A quartet tree `ab|cd` is the pair of its cherries
`{a,b}`, `{c,d}` (`QuartetTree`); `Q` is a finite set of them. An unrooted tree on `V` is the family
of the sides of its splits (`IsUnrootedTree`), and it satisfies (displays) `ab|cd` when one of its
sides contains `a, b` and neither `c` nor `d`, or the reverse (`Displays`). A cut `(S, S̄)` of the
graph `G(Q)` is a set `S` of taxa, the same cut as `Sᶜ`; it is nonempty when both parts are.
`G(Q)` has, for each `ab|cd ∈ Q`, the good edges `(a,c), (a,d), (b,c), (b,d)` and the bad edges
`(a,b), (c,d)`, counted with multiplicity; `good Q S` and `bad Q S` count those in the cut. The edge
ratio `edgeRatio Q S` is `good / bad` (the paper's `ρ`, undefined for a perfect cut, one with no bad
edge: every statement that uses it assumes a bad edge); `ratioStar Q` is `ρ*`, the largest edge ratio,
defined (`some`) when there is a nonempty cut and no perfect one. `weights Q α` weighs the good edges
`1` and the bad ones `-α` (Eq. 1); `IsMaxCut W S` says that `S` is a maximum cut for the weights `W`.

**The algorithms.** `pmc Q maxCut ε` is Parametric MaxCut (p. 709) on `G(Q)` with the procedure
`maxCut` for MaxCut and the precision `ε`: the cut it returns (the last nonempty cut found, or `none`)
and the number of calls to MaxCut. `qmcPMC maxCut ε Q` is QMC (p. 710) with Parametric MaxCut as its
divide step; `qmc divide Q` is QMC with any divide step. A subproblem on the part `E` has the taxa
`Option E`, `none` being its artificial taxon; it receives the quartet trees with all four taxa in `E`
and those with three, the fourth replaced by `none` (`subQuartets`); its tree and the other part's are
joined at their artificial taxa (`conquer`). QMC recurses with a budget of as many steps as taxa,
which suffices when every cut has two taxa or more on each side, and returns `none` when the budget
runs out (the paper's algorithm "might run forever" after a singleton cut) or when the divide step
returns no nonempty cut. `EveryStep divide P V Q` says that at every step of the (finite) run of QMC
from `Q`, the divide step returns a cut with the property `P`.

**Parsimony.** A phylogenetic tree over `X` is a `SimpleGraph` that is a tree whose leaves (degree
one) are labelled bijectively by `X` (`IsPhylogeneticTree`); it satisfies the quartet tree `ab|cd`
when one of its edges separates `a, b` from `c, d` (`SatisfiesQuartet`). MRP codes `ab|cd` as the
character `0` on one cherry, `1` on the other, missing elsewhere (`mrpCharacter`); the parsimony score
of a character is the least number of edges with different states at their ends, over the
assignments of states to the vertices that agree with the character (`parsimonyScore`).

**The theorems.**

* `observation1`: a satisfied quartet tree puts four good edges in the cut, a deferred one two good
  and one bad, a violated one two good and two bad.
* `observation2`, `observation3`: for `α > 0`, a cut with ratio above `α` makes every maximum cut
  weigh more than the empty cut; a cut with ratio below `α` weighs less than it.
* `corollary1`: when `G(Q)` has no perfect cut and `C*` is the only cut of largest ratio, it is the
  maximum cut for every `α` below `ρ*` close enough to it.
* `observation4`, `corollary2`: when every taxon is in a quartet tree of `Q`, singleton cuts have ratio
  `2`; and `ρ* ≥ 2` wherever it is defined.
* `observation5`: `G(Q)` has `4|Q|` good edges, and, on two taxa or more, `ρ*` is defined and at most
  `4|Q|` iff `G(Q)` has no perfect cut.
* `observation6`: for `α > 4|Q|`, a nonempty maximum cut is perfect.
* `observation7`: with an exact MaxCut and `0 < ε < 1`, Parametric MaxCut returns a nonempty cut with
  a bad edge and `|ρ(C) - ρ*| < ε`. `observation7_false`: for `ε ≥ 1` it may return no cut. (The
  paper states Observation 7 for every `ε`.)
* `corollary3`: Parametric MaxCut calls MaxCut at most `2 log₂|Q| + log₂ max(1, 1/ε) + 6` times,
  `O(log |Q|)` for a fixed `ε`.
* `exists_nonsingleton`: on four taxa or more, with `Q` nonempty, some cut with two taxa or more on
  each side has at least twice as many good edges as bad ones, and a good edge.
* `terminates`: when the divide step returns a cut with two taxa or more on each side for every
  nonempty set of quartet trees, QMC returns a tree.
* `claim` (the Claim of Section 2.5): if some unrooted tree satisfies every quartet tree of `Q`, and at
  every step Parametric MaxCut returns a split consistent with that step's quartet trees (two taxa or
  more on each side, and a side of a tree satisfying them all), QMC returns an unrooted tree that
  satisfies every quartet tree of `Q`.
* `observation8`: the parsimony score of the character of a quartet tree is `1` on a phylogenetic
  tree that satisfies it, and `2` otherwise. `mrpScore_eq`: the MRP score of a tree is `2|Q|` minus
  the number of quartet trees it satisfies.
* `fig4` (compared theorem): the cut `{1,2,5} | {3,4}` of the graph of 12|34 and 13|45 has six good
  and two bad edges (Fig. 4; taxon `k` of the paper is `k - 1`).
-/

-- BEGIN SHARED DEFINITIONS

@[expose] public noncomputable section

namespace Qmc.Model

open Finset
open scoped Classical

/-! ## Quartet trees and unrooted trees -/

section Trees

variable {X : Type*} [DecidableEq X]

/-- A resolved quartet tree `ab|cd`: the unordered pair of its cherries `{a,b}`, `{c,d}`. -/
def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance [Fintype X] : Fintype (QuartetTree X) := Fintype.ofFinite _

/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

/-- Taxa `a`, `e` are separated in the quartet tree `s`: they lie in different cherries. -/
def Separated (s : QuartetTree X) (a e : X) : Prop :=
  a ∈ s.taxa ∧ e ∈ s.taxa ∧ ∀ B ∈ s.val, ¬ (a ∈ B ∧ e ∈ B)

variable [Fintype X]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The unrooted tree of a rooted tree `G`: the sides of the splits induced by its non-root
clusters. -/
def unroot (G : Finset (Finset X)) : Finset (Finset X) :=
  G.erase univ ∪ (G.erase univ).image compl

/-- An unrooted phylogenetic tree on `X`, given by the sides of its splits (pendant edges
included). -/
def IsUnrootedTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T

/-- The tree displays (satisfies) the quartet tree `ab|cd`: some split restricts to `ab|cd`. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

end Trees

/-! ## The quartet graph `G(Q)` and its cuts -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of the bad edge `(X, Y)` of the quartet graph of the weighted quartet trees `w`: the
total weight of the quartet trees in which `X, Y` form a cherry. -/
def badEdge (w : QuartetTree V → ℝ) (X Y : V) : ℝ :=
  ∑ q, if ({X, Y} : Finset V) ∈ q.val then w q else 0

/-- The weight of the good edge `(X, Y)` of the quartet graph: the total weight of the quartet trees
in which `X` and `Y` are in different cherries. -/
def goodEdge (w : QuartetTree V → ℝ) (X Y : V) : ℝ :=
  ∑ q, if Separated q X Y then w q else 0

/-- The weight `1` on the quartet trees of `Q`: the graph `G(Q)`. -/
def qWeight (Q : Finset (QuartetTree V)) (q : QuartetTree V) : ℝ := if q ∈ Q then 1 else 0

/-- A cut `(S, S̄)` is nonempty when both its parts are. -/
def IsNonemptyCut (S : Finset V) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

/-- The good edges of the quartet tree `q` in the cut `S`. -/
def goodIn (q : QuartetTree V) (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => Separated q p.1 p.2).card

/-- The bad edges of the quartet tree `q` in the cut `S`. -/
def badIn (q : QuartetTree V) (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => ({p.1, p.2} : Finset V) ∈ q.val).card

/-- The number of good edges of `G(Q)` in the cut `S`. -/
def good (Q : Finset (QuartetTree V)) (S : Finset V) : ℕ := ∑ q ∈ Q, goodIn q S

/-- The number of bad edges of `G(Q)` in the cut `S`. -/
def bad (Q : Finset (QuartetTree V)) (S : Finset V) : ℕ := ∑ q ∈ Q, badIn q S

/-- The partition `(S, Sᶜ)` satisfies the quartet tree: `S` meets its taxa in a cherry. -/
def Satisfies (S : Finset V) (q : QuartetTree V) : Prop := S ∩ q.taxa ∈ q.val

/-- The partition violates the quartet tree: two of its taxa in `S`, not a cherry. -/
def Violates (S : Finset V) (q : QuartetTree V) : Prop :=
  (S ∩ q.taxa).card = 2 ∧ S ∩ q.taxa ∉ q.val

/-- The partition defers the quartet tree: one part holds three of its taxa, the other one. -/
def Defers (S : Finset V) (q : QuartetTree V) : Prop :=
  (S ∩ q.taxa).card = 1 ∨ (S ∩ q.taxa).card = 3

/-- The weight of the cut `S` for the edge weights `W`. -/
def cutWeight (W : V → V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, ∑ y ∈ Sᶜ, W x y

/-- `S` is a maximum cut for the edge weights `W`. -/
def IsMaxCut (W : V → V → ℝ) (S : Finset V) : Prop := ∀ S', cutWeight W S' ≤ cutWeight W S

/-- The weights of `G(Q)` for the ratio `α`: good edges weigh `1`, bad edges `-α`. -/
def weights (Q : Finset (QuartetTree V)) (α : ℝ) (x y : V) : ℝ :=
  goodEdge (qWeight Q) x y - α * badEdge (qWeight Q) x y

/-- The edge ratio `ρ(C)` of the cut `S` (Definition 1): its good edges over its bad edges. -/
def edgeRatio (Q : Finset (QuartetTree V)) (S : Finset V) : ℝ := (good Q S : ℝ) / bad Q S

/-- A perfect cut has no bad edge (Definition 2). -/
def IsPerfect (Q : Finset (QuartetTree V)) (S : Finset V) : Prop := bad Q S = 0

/-- `G(Q)` has a perfect cut. -/
def HasPerfectCut (Q : Finset (QuartetTree V)) : Prop := ∃ S, IsNonemptyCut S ∧ IsPerfect Q S

/-- The singleton cut `(V ∖ v, {v})` (Definition 2), either part named. -/
def IsSingletonCut (S : Finset V) : Prop := ∃ v, S = {v} ∨ S = {v}ᶜ

/-- `ρ*`, the optimal edge ratio, defined when there is a nonempty cut and no perfect one. -/
def ratioStar (Q : Finset (QuartetTree V)) : Option ℝ :=
  if h : (∃ S : Finset V, IsNonemptyCut S) ∧ ¬ HasPerfectCut Q then
    some ((univ.filter IsNonemptyCut).sup' (by
      obtain ⟨S, hS⟩ := h.1
      exact ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩⟩) (edgeRatio Q))
  else none

/-- The number of good edges of `G(Q)`, `|E_g|`. -/
def goodEdgeCount (Q : Finset (QuartetTree V)) : ℝ := (∑ x, ∑ y, goodEdge (qWeight Q) x y) / 2

/-- Every taxon is a taxon of a quartet tree of `Q`. -/
def Covers (Q : Finset (QuartetTree V)) : Prop := ∀ v : V, ∃ q ∈ Q, v ∈ q.taxa

end Graph

/-! ## Parametric MaxCut -/

section Parametric

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The state of Parametric MaxCut after step 2. -/
structure Search (V : Type*) where
  /-- The last value of `α`. -/
  α : ℝ
  /-- The last nonempty cut that MaxCut returned. -/
  found : Option (Finset V)
  /-- The number of calls to MaxCut. -/
  calls : ℕ

/-- Step 2 of Parametric MaxCut (Snir, Rao 2010, p. 709): while `α ≤ |E_g|` (with `α > 0`), MaxCut
at `α` (steps 2a-2b); stop at the first empty cut (2c), else double `α` (2d). The result is the last
`α`, the last nonempty cut found and the number of calls to MaxCut. -/
def doubling (mc : ℝ → Finset V) (Eg α : ℝ) (found : Option (Finset V)) (calls : ℕ) : Search V :=
  if h : 0 < α ∧ α ≤ Eg then
    if IsNonemptyCut (mc α) then doubling mc Eg (2 * α) (some (mc α)) (calls + 1)
    else ⟨α, found, calls + 1⟩
  else ⟨α, found, calls⟩
termination_by ⌈2 * Eg / α⌉₊
decreasing_by
  obtain ⟨hα, hle⟩ := h
  have h2 : 2 * Eg / (2 * α) = Eg / α := by field_simp
  rw [h2, show 2 * Eg / α = 2 * (Eg / α) by ring]
  -- `⌈x⌉ < ⌈2x⌉` for `x = |E_g|/α ≥ 1`.
  have hx : 1 ≤ Eg / α := (one_le_div hα).2 hle
  have := Nat.ceil_le_ceil (show Eg / α + 1 ≤ 2 * (Eg / α) by linarith)
  rw [Nat.ceil_add_one (by linarith)] at this
  omega

/-- Step 6 of Parametric MaxCut: while `b_u - b_l > ε` (with `ε > 0`), MaxCut at the midpoint `α`
(6a-6c); an empty cut lowers `b_u` to `α` (6d), a nonempty one raises `b_l` to `α` (6e) and is kept.
The result is the last nonempty cut found and the number of calls to MaxCut. -/
def bisection (mc : ℝ → Finset V) (ε bu bl : ℝ) (found : Option (Finset V)) (calls : ℕ) :
    Option (Finset V) × ℕ :=
  if h : 0 < ε ∧ ε < bu - bl then
    if IsNonemptyCut (mc ((bu + bl) / 2)) then
      bisection mc ε bu ((bu + bl) / 2) (some (mc ((bu + bl) / 2))) (calls + 1)
    else bisection mc ε ((bu + bl) / 2) bl found (calls + 1)
  else (found, calls)
termination_by ⌈(bu - bl) / ε⌉₊
decreasing_by
  all_goals
    obtain ⟨hε, hlt⟩ := h
    first
      | rw [show (bu - (bu + bl) / 2) / ε = (bu - bl) / ε / 2 by ring]
      | rw [show ((bu + bl) / 2 - bl) / ε = (bu - bl) / ε / 2 by ring]
    -- `⌈x/2⌉ < ⌈x⌉` for `x = (b_u - b_l)/ε > 1`.
    have hx : 1 < (bu - bl) / ε := (one_lt_div hε).2 hlt
    have hc : 2 ≤ ⌈(bu - bl) / ε⌉₊ := by
      have := Nat.lt_ceil.2 (show ((1 : ℕ) : ℝ) < (bu - bl) / ε by simpa using hx)
      omega
    have hle : ⌈(bu - bl) / ε / 2⌉₊ ≤ ⌈(bu - bl) / ε⌉₊ - 1 := by
      rw [Nat.ceil_le]
      have hx' : (bu - bl) / ε ≤ ⌈(bu - bl) / ε⌉₊ := Nat.le_ceil _
      have h2 : (2 : ℝ) ≤ ⌈(bu - bl) / ε⌉₊ := by exact_mod_cast hc
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    omega

/-- Parametric MaxCut (Snir, Rao 2010, p. 709), with MaxCut `mc` (the cut it returns for the ratio
`α`), `Eg = |E_g|` and precision `ε`: the cut it returns, if any, and the number of calls to MaxCut.
Step 1 sets `α = 2`; step 3 returns the cut found when the doubling ends with `α > |E_g|`; steps 4-6
bisect `[α/2, α]`. The listing has no return statement after step 6: the algorithm returns the last
nonempty cut found. -/
def parametricMaxCut (mc : ℝ → Finset V) (Eg ε : ℝ) : Option (Finset V) × ℕ :=
  let s := doubling mc Eg 2 none 0
  if Eg < s.α then (s.found, s.calls)
  else bisection mc ε s.α (s.α / 2) s.found s.calls

/-- Parametric MaxCut on `G(Q)`, with the procedure `maxCut` for MaxCut on weighted graphs. -/
def pmc (Q : Finset (QuartetTree V)) (maxCut : (V → V → ℝ) → Finset V) (ε : ℝ) :
    Option (Finset V) × ℕ :=
  parametricMaxCut (fun α => maxCut (weights Q α)) (goodEdgeCount Q) ε

end Parametric

/-! ## QMC -/

section Conquer

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A side of a tree of the subproblem on `E` (taxa `Option E`, `none` the artificial taxon),
lifted to the species. -/
def liftSide (E : Finset S) (A : Finset (Option E)) : Finset S :=
  univ.filter fun x => if hx : x ∈ E then some ⟨x, hx⟩ ∈ A else none ∈ A

/-- The taxon of the subproblem on `F` that stands for the species `x`. -/
def toSide (F : Finset S) (x : S) : Option F :=
  if hx : x ∈ F then some ⟨x, hx⟩ else none

/-- The trees of the subproblems on `E` and `Eᶜ`, joined at their artificial taxa. -/
def conquer (E : Finset S) (T₁ : Finset (Finset (Option E)))
    (T₂ : Finset (Finset (Option (Eᶜ : Finset S)))) : Finset (Finset S) :=
  T₁.image (liftSide E) ∪ T₂.image (liftSide Eᶜ)

/-- The quartet tree `r` of the subproblem on `F` is the quartet tree `q` read in it. -/
def IsLift (F : Finset S) (r : QuartetTree (Option F)) (q : QuartetTree S) : Prop :=
  r.val = q.val.image (Finset.image (toSide F))

variable (S) in
/-- The tree of depth one on `S`, all taxa sister. -/
def starTree : Finset (Finset S) :=
  (univ.image (fun x => ({x} : Finset S)) ∪ univ.image (fun x => ({x}ᶜ : Finset S))).filter
    fun A => A.Nonempty ∧ Aᶜ.Nonempty

end Conquer

/-- The divide step of QMC. -/
abbrev Divide :=
  ∀ {U : Type} [Fintype U] [DecidableEq U], Finset (QuartetTree U) → Option (Finset U)

/-- A procedure for MaxCut on weighted graphs. -/
abbrev MaxCutProc := ∀ {U : Type} [Fintype U] [DecidableEq U], (U → U → ℝ) → Finset U

/-- The divide step of QMC: Parametric MaxCut on `G(Q)`. -/
def pmcDivide (maxCut : MaxCutProc) (ε : ℝ) : Divide := fun Q => (pmc Q maxCut ε).1

section Algorithm

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Step 4 of QMC: the quartet trees of the subproblem on `E`. -/
def subQuartets (E : Finset V) (Q : Finset (QuartetTree V)) : Finset (QuartetTree (Option E)) :=
  univ.filter fun r => ∃ q ∈ Q, (q.taxa \ E).card ≤ 1 ∧ IsLift E r q

/-- QMC with the divide step `divide` and a budget of `n` recursive steps. -/
def qmcAux (divide : Divide) : ℕ → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Finset (QuartetTree V) → Option (Finset (Finset V))
  | n, V, _, _, Q =>
    if Q = ∅ then some (starTree V)
    else match n, divide Q with
      | 0, _ => none
      | _ + 1, none => none
      | m + 1, some E =>
        if IsNonemptyCut E then
          match qmcAux divide m (subQuartets E Q), qmcAux divide m (subQuartets Eᶜ Q) with
          | some T₁, some T₂ => some (conquer E T₁ T₂)
          | _, _ => none
        else none

/-- QMC on the taxa `V`, with a budget of as many steps as taxa. -/
def qmc (divide : Divide) (Q : Finset (QuartetTree V)) : Option (Finset (Finset V)) :=
  qmcAux divide (Fintype.card V) Q

/-- QMC itself, with Parametric MaxCut as its divide step. -/
def qmcPMC (maxCut : MaxCutProc) (ε : ℝ) (Q : Finset (QuartetTree V)) :
    Option (Finset (Finset V)) :=
  qmc (pmcDivide maxCut ε) Q

end Algorithm

/-- A split `E | Eᶜ` consistent with the quartet trees `Q`: an internal edge of a tree that satisfies
every quartet tree of `Q`. -/
def SplitConsistent {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U))
    (E : Finset U) : Prop :=
  2 ≤ E.card ∧ 2 ≤ Eᶜ.card ∧ ∃ T, IsUnrootedTree T ∧ E ∈ T ∧ ∀ q ∈ Q, Displays T q

/-- The divide step returns, at every step of QMC from the quartet trees `Q`, a cut with the
property `P`. -/
inductive EveryStep (divide : Divide)
    (P : ∀ {U : Type} [Fintype U] [DecidableEq U], Finset (QuartetTree U) → Finset U → Prop) :
    ∀ (U : Type) [Fintype U] [DecidableEq U], Finset (QuartetTree U) → Prop
  | empty {U : Type} [Fintype U] [DecidableEq U] {Q : Finset (QuartetTree U)} :
      Q = ∅ → EveryStep divide P U Q
  | step {U : Type} [Fintype U] [DecidableEq U] {Q : Finset (QuartetTree U)} {E : Finset U} :
      divide Q = some E → P Q E → EveryStep divide P (Option E) (subQuartets E Q) →
      EveryStep divide P (Option (Eᶜ : Finset U)) (subQuartets Eᶜ Q) → EveryStep divide P U Q

/-! ## Parsimony and MRP -/

section Parsimony

variable {W X : Type*} [Fintype W] [DecidableEq W]

/-- The changes of the assignment of states `f`: the edges of `G` whose ends differ. -/
def changes (G : SimpleGraph W) [DecidableRel G.Adj] (f : W → Bool) : ℕ :=
  (G.edgeFinset.filter fun e => e.lift ⟨fun u v => f u != f v, fun _ _ => bne_comm⟩).card

/-- The assignment `f` extends the character `χ` on the labels `φ`. -/
def Extends (φ : X → W) (χ : X → Option Bool) (f : W → Bool) : Prop :=
  ∀ x b, χ x = some b → f (φ x) = b

/-- The parsimony score of the character `χ` on the graph `G` labelled by `φ`. -/
def parsimonyScore (G : SimpleGraph W) [DecidableRel G.Adj] (φ : X → W) (χ : X → Option Bool) :
    ℕ :=
  sInf {n | ∃ f, Extends φ χ f ∧ changes G f = n}

/-- A phylogenetic tree over `X`: a tree whose leaves are in bijection with `X` through `φ`. -/
structure IsPhylogeneticTree (T : SimpleGraph W) [DecidableRel T.Adj] (φ : X → W) : Prop where
  isTree : T.IsTree
  injective : Function.Injective φ
  degree_eq_one : ∀ x, T.degree (φ x) = 1
  mem_range : ∀ w, T.degree w = 1 → w ∈ Set.range φ

/-- The side of the split of the edge `e` containing `x`. -/
def edgeSide (T : SimpleGraph W) (φ : X → W) (e : Sym2 W) (x : X) : Set X :=
  {y | (T.deleteEdges {e}).Reachable (φ x) (φ y)}

/-- The split system of `T`, as the family of sides of the splits of its edges. -/
def splitSides (T : SimpleGraph W) (φ : X → W) : Set (Set X) :=
  {A | ∃ e ∈ T.edgeSet, ∃ x, A = edgeSide T φ e x}

variable [DecidableEq X]

/-- The tree `T` satisfies the quartet tree `q`: one of its edges separates its cherries. -/
def SatisfiesQuartet (T : SimpleGraph W) (φ : X → W) (q : QuartetTree X) : Prop :=
  ∃ U ∈ splitSides T φ, ∃ B ∈ q.val, ∀ x ∈ q.taxa, x ∈ U ↔ x ∈ B

/-- A cherry of the quartet tree `q`, the taxa that MRP codes `0`. -/
def mrpCherry (q : QuartetTree X) : Finset X := Classical.epsilon fun B => B ∈ q.val

/-- The character of MRP that codes the quartet tree `q`. -/
def mrpCharacter (q : QuartetTree X) (s : X) : Option Bool :=
  if s ∈ mrpCherry q then some false else if s ∈ q.taxa then some true else none

/-- The MRP score of the tree `T` for the quartet trees `Q`. -/
def mrpScore (T : SimpleGraph W) [DecidableRel T.Adj] (φ : X → W) (Q : Finset (QuartetTree X)) : ℕ :=
  ∑ q ∈ Q, parsimonyScore T φ (mrpCharacter q)

end Parsimony

end Qmc.Model

end

-- END SHARED DEFINITIONS

public section

namespace QmcChallenge

open Finset Qmc.Model
open scoped Classical

/-- **Observation 1** (Snir, Rao 2010, p. 706). -/
theorem observation1 {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (q : QuartetTree V) :
    (Satisfies S q → goodIn q S = 4 ∧ badIn q S = 0) ∧
      (Defers S q → goodIn q S = 2 ∧ badIn q S = 1) ∧
      (Violates S q → goodIn q S = 2 ∧ badIn q S = 2) := by
  sorry

/-- **Observation 2** (p. 708). -/
theorem observation2 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)} {α : ℝ}
    (hα : 0 < α) {S' : Finset V} (hS' : 0 < bad Q S') (hρ : α < edgeRatio Q S') {S : Finset V}
    (hS : IsMaxCut (weights Q α) S) :
    cutWeight (weights Q α) ∅ < cutWeight (weights Q α) S := by
  sorry

/-- **Observation 3** (p. 708). -/
theorem observation3 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)} {α : ℝ}
    {S' : Finset V} (hS' : 0 < bad Q S') (hρ : edgeRatio Q S' < α) :
    cutWeight (weights Q α) S' < cutWeight (weights Q α) ∅ := by
  sorry

/-- **Corollary 1** (p. 708). -/
theorem corollary1 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (hnp : ¬ HasPerfectCut Q) {C : Finset V} (hC : IsNonemptyCut C)
    (huniq : ∀ S, IsNonemptyCut S → S ≠ C → S ≠ Cᶜ → edgeRatio Q S < edgeRatio Q C) :
    ∃ α₀ < edgeRatio Q C, ∀ α, α₀ < α → α < edgeRatio Q C →
      ∀ S, IsMaxCut (weights Q α) S → S = C ∨ S = Cᶜ := by
  sorry

/-- **Observation 4** (p. 708). -/
theorem observation4 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (hcov : Covers Q) {S : Finset V} (hS : IsSingletonCut S) :
    0 < bad Q S ∧ edgeRatio Q S = 2 := by
  sorry

/-- **Corollary 2** (p. 708). -/
theorem corollary2 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    {r : ℝ} (hr : ratioStar Q = some r) : 2 ≤ r := by
  sorry

/-- **Observation 5** (p. 708). -/
theorem observation5 {V : Type*} [Fintype V] [DecidableEq V] (Q : Finset (QuartetTree V))
    (h2 : 2 ≤ Fintype.card V) :
    goodEdgeCount Q = 4 * Q.card ∧
      ((∃ r, ratioStar Q = some r ∧ r ≤ goodEdgeCount Q) ↔ ¬ HasPerfectCut Q) := by
  sorry

/-- **Observation 6** (p. 708-709). -/
theorem observation6 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)} {α : ℝ}
    (hα : 4 * (Q.card : ℝ) < α) {S : Finset V} (hS : IsNonemptyCut S)
    (hmax : IsMaxCut (weights Q α) S) : IsPerfect Q S ∧ HasPerfectCut Q := by
  sorry

/-- **Observation 7** (p. 709), for `0 < ε < 1`. -/
theorem observation7 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {r : ℝ} (hr : ratioStar Q = some r) :
    ∃ C, (pmc Q maxCut ε).1 = some C ∧ IsNonemptyCut C ∧ 0 < bad Q C ∧
      |edgeRatio Q C - r| < ε := by
  sorry

/-- Observation 7 (p. 709) fails for `ε ≥ 1`. -/
theorem observation7_false :
    ∃ (Q : Finset (QuartetTree (Fin 4))) (maxCut : (Fin 4 → Fin 4 → ℝ) → Finset (Fin 4)),
      (∀ W, IsMaxCut W (maxCut W)) ∧ ratioStar Q = some 2 ∧
      ∀ ε : ℝ, 1 ≤ ε → (pmc Q maxCut ε).1 = none := by
  sorry

/-- **Corollary 3** (p. 709). -/
theorem corollary3 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hQ : Q.Nonempty) :
    ((pmc Q maxCut ε).2 : ℝ) ≤ 2 * Real.logb 2 Q.card + Real.logb 2 (max 1 (1 / ε)) + 6 := by
  sorry

/-- There are always nonsingleton cuts with ratio at least 2 (p. 710). -/
theorem exists_nonsingleton {V : Type*} [Fintype V] [DecidableEq V] (h4 : 4 ≤ Fintype.card V)
    {Q : Finset (QuartetTree V)} (hQ : Q.Nonempty) :
    ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ 2 * bad Q S ≤ good Q S ∧ 0 < good Q S := by
  sorry

/-- Assuming nonsingleton cuts are found, QMC terminates (p. 710). -/
theorem terminates {V : Type} [Fintype V] [DecidableEq V] (divide : Divide)
    (hdiv : ∀ {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U)), Q.Nonempty →
      ∃ E, divide Q = some E ∧ 2 ≤ E.card ∧ 2 ≤ Eᶜ.card)
    (Q : Finset (QuartetTree V)) : (qmc divide Q).isSome := by
  sorry

/-- The **Claim** (p. 710). -/
theorem claim {V : Type} [Fintype V] [DecidableEq V] (maxCut : MaxCutProc) (ε : ℝ)
    {Q : Finset (QuartetTree V)} (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q)
    (hsteps : EveryStep (pmcDivide maxCut ε) SplitConsistent V Q) :
    ∃ T, qmcPMC maxCut ε Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q := by
  sorry

/-- **Observation 8** (p. 712). -/
theorem observation8 {W X : Type*} [Fintype W] [DecidableEq W] [DecidableEq X]
    {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W} (hT : IsPhylogeneticTree T φ)
    (q : QuartetTree X) :
    parsimonyScore T φ (mrpCharacter q) = if SatisfiesQuartet T φ q then 1 else 2 := by
  sorry

/-- The MRP score on a quartet input is the maximum quartet consistency score (p. 712). -/
theorem mrpScore_eq {W X : Type*} [Fintype W] [DecidableEq W] [DecidableEq X]
    {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W} (hT : IsPhylogeneticTree T φ)
    (Q : Finset (QuartetTree X)) :
    mrpScore T φ Q + (Q.filter (SatisfiesQuartet T φ)).card = 2 * Q.card := by
  sorry

/-- Fig. 4 (p. 707), a compared theorem: the cut `{1,2,5} | {3,4}` of the graph of the quartet trees
12|34 and 13|45 has six good and two bad edges. -/
theorem fig4 :
    good ({⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩,
        ⟨{{0, 2}, {3, 4}}, by unfold IsQuartetTree; decide⟩} : Finset (QuartetTree (Fin 5)))
        {0, 1, 4} = 6 ∧
      bad ({⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩,
        ⟨{{0, 2}, {3, 4}}, by unfold IsQuartetTree; decide⟩} : Finset (QuartetTree (Fin 5)))
        {0, 1, 4} = 2 := by
  sorry

end QmcChallenge

end
