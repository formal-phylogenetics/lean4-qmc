module

public import Qmc.Parametric
public import Phylogenetics.Tree.Amalgamation.Conquer

/-!
# The high-level algorithm QMC (Snir, Rao 2010, Section 2.5)

`QMC(V, Q)`:

1. let `V` be the set of taxa;
2. if `Q = ∅`, return a tree of depth 1 with all `V` sister taxa;
3. `C = (V₁, V₂) ← Parametric MaxCut(G(Q))`;
4. for `i = 1, 2`: `V_i ← V_i ∪ {x_i}` with `x_i` a new artificial taxon;
   `Q_i ← {q = ((a,b),(c,d)) ∈ Q : a, b, c, d ∈ V_i}`; for every `q = ((a,b),(c,d)) ∈ Q` with
   `a, b, c ∈ V_i` and `d ∈ V_{3-i}`, `Q_i ← Q_i ∪ {((a,b),(c,x_i))}`; `T_i ← QMC(V_i, Q_i)`;
5. join `T₁` and `T₂` by removing `x₁`, `x₂` and connecting their two pendant edges;
6. return the resulting tree.

The taxa of a subproblem are a type: the subproblem on the part `E` of `V` has the taxa
`Option E`, `none` being its artificial taxon, new by construction (the paper names it with the level
of the recursion, footnote 1). Its quartets (`subQuartets`) are those of `Q` with at most one taxon
outside `E`, read in the subproblem (`Phylogenetics.Amalgamation.IsLift`); the join is
`Phylogenetics.Amalgamation.conquer`, the tree of depth 1 `Phylogenetics.Amalgamation.starTree`.

The divide step of step 3 is a parameter (`Divide`), Parametric MaxCut on `G(Q)` for QMC itself
(`pmcDivide`); it returns a cut, or nothing. The paper's algorithm "might run forever" after a
singleton cut: it recurses on as many taxa. `qmcAux` recurses with a budget of steps and returns
nothing when the budget runs out, or when the divide step returns no nonempty cut; a larger budget
returns the same tree (`qmcAux_mono`). `qmc` gives it the number of taxa, enough when every cut has
two taxa or more on each side (`terminates`). After a singleton cut the paper's algorithm may still
end, after more levels than taxa, or run forever (`singletonDivide_forever`).

* `s2.5:nonsingleton`: there are always nonsingleton cuts with ratio at least 2.
* `s2.5:terminate`: if such cuts are found, the algorithm terminates.
* The **Claim** (`claim`): if `Q` is consistent with some tree, and QMC finds at every step a split
  consistent with the quartets of that step, it returns a tree consistent with `Q`.
-/

@[expose] public noncomputable section

namespace Qmc

open Finset Phylogenetics Phylogenetics.Amalgamation
open scoped Classical

/-- The divide step of QMC: for the quartet trees of a subproblem, a cut of its taxa, or nothing. -/
abbrev Divide :=
  ∀ {U : Type} [Fintype U] [DecidableEq U], Finset (QuartetTree U) → Option (Finset U)

/-- A procedure for MaxCut on weighted graphs, on every finite set of vertices. -/
abbrev MaxCutProc := ∀ {U : Type} [Fintype U] [DecidableEq U], (U → U → ℝ) → Finset U

/-- The divide step of QMC (`alg:qmc`, step 3): Parametric MaxCut on `G(Q)`. -/
def pmcDivide (maxCut : MaxCutProc) (ε : ℝ) : Divide := fun Q => (pmc Q maxCut ε).1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Step 4 of QMC (`alg:qmc`): the quartet trees of the subproblem on the part `E`, those of `Q`
with all four taxa in `E` and those with three in `E`, the fourth replaced by the artificial taxon.
The listing writes the second kind as `q = ((a,b),(c,d))` with `a, b, c ∈ V_i` and `d ∈ V_{3-i}`; a
quartet tree is unordered, and any one of its taxa may be the one outside, as here. -/
def subQuartets (E : Finset V) (Q : Finset (QuartetTree V)) : Finset (QuartetTree (Option E)) :=
  univ.filter fun r => ∃ q ∈ Q, (q.taxa \ E).card ≤ 1 ∧ IsLift E r q

/-- The quartet trees of a subproblem are the two kinds of step 4 of QMC. -/
theorem mem_subQuartets {E : Finset V} {Q : Finset (QuartetTree V)}
    {r : QuartetTree (Option E)} :
    r ∈ subQuartets E Q ↔ ∃ q ∈ Q, (q.taxa ⊆ E ∨ (q.taxa \ E).card = 1) ∧ IsLift E r q := by
  sorry

/-- QMC (`alg:qmc`) with the divide step `divide` and a budget of `n` recursive steps: a tree on the
taxa, given by the sides of its splits, or nothing when the divide step returns no nonempty cut or
the budget runs out. -/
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

/-- QMC (`alg:qmc`) on the taxa `V`, with a budget of as many steps as taxa. -/
def qmc (divide : Divide) (Q : Finset (QuartetTree V)) : Option (Finset (Finset V)) :=
  qmcAux divide (Fintype.card V) Q

/-- QMC itself: its divide step is Parametric MaxCut, with the procedure `maxCut` for MaxCut and the
precision `ε`. -/
def qmcPMC (maxCut : MaxCutProc) (ε : ℝ) (Q : Finset (QuartetTree V)) :
    Option (Finset (Finset V)) :=
  qmc (pmcDivide maxCut ε) Q

/-! ### Termination -/

/-- `s2.5:nonsingleton`: "it can be shown that there are always nonsingleton cuts with ratio at least
2": on four taxa or more, some cut with two taxa on each side or more has at least twice as many good
edges as bad ones, and some good edge (ratio at least 2, or a perfect cut). The paper gives no proof;
the proof here averages over the cuts with two taxa on one side, on which `good - 2 bad` sums to `0`. -/
theorem exists_nonsingleton {V : Type*} [Fintype V] [DecidableEq V] (h4 : 4 ≤ Fintype.card V)
    {Q : Finset (QuartetTree V)}
    (hQ : Q.Nonempty) :
    ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ 2 * bad Q S ≤ good Q S ∧ 0 < good Q S := by
  sorry

/-- `s2.5:terminate`: "Assuming we can find these cuts (by the properties of Parametric MaxCut), the
algorithm will terminate": if the divide step returns, for nonempty quartets, a cut with two taxa or
more on each side, QMC returns a tree. -/
theorem terminates (divide : Divide)
    (hdiv : ∀ {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U)), Q.Nonempty →
      ∃ E, divide Q = some E ∧ 2 ≤ E.card ∧ 2 ≤ Eᶜ.card)
    (Q : Finset (QuartetTree V)) : (qmc divide Q).isSome := by
  sorry

/-- QMC returns the same tree with a larger budget: the budget only cuts runs short. -/
theorem qmcAux_mono (divide : Divide) {n m : ℕ} (hnm : n ≤ m) {Q : Finset (QuartetTree V)}
    {T : Finset (Finset V)} (h : qmcAux divide n Q = some T) : qmcAux divide m Q = some T := by
  sorry

/-- A divide step that returns a singleton cut: the first taxon of a quartet tree, against the
others. -/
def singletonDivide : Divide := fun {_} _ _ Q =>
  if h : Q.Nonempty then
    some {(card_pos.1 (by rw [h.choose.card_taxa]; norm_num) : h.choose.taxa.Nonempty).choose}
  else none

/-- `s2.5:forever`: "if a singleton cut is returned, the algorithm might run forever": with a divide
step that returns singleton cuts, QMC never returns on nonempty quartet trees, whatever its budget.
The subproblem on the other part has as many taxa, with the artificial taxon for the singleton, and
receives every quartet tree. -/
theorem singletonDivide_forever (n : ℕ) {Q : Finset (QuartetTree V)} (hQ : Q.Nonempty) :
    qmcAux singletonDivide n Q = none := by
  sorry

/-- The trees returned by QMC are unrooted trees on the taxa, when there are taxa. -/
theorem isUnrootedTree_of_qmc [Nonempty V] (divide : Divide) {Q : Finset (QuartetTree V)}
    {T : Finset (Finset V)} (h : qmc divide Q = some T) : IsUnrootedTree T := by
  sorry

/-! ### The Claim -/

/-- A split `E | Eᶜ` consistent with the quartet trees `Q`: an internal edge (two taxa or more on
each side, as the splits counted in the proof of the Claim) of some tree that satisfies every quartet
tree of `Q`, in the sense of `def:tree` (a set of trees is consistent when one tree satisfies all of
them). -/
def SplitConsistent {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U))
    (E : Finset U) : Prop :=
  2 ≤ E.card ∧ 2 ≤ Eᶜ.card ∧ ∃ T, IsUnrootedTree T ∧ E ∈ T ∧ ∀ q ∈ Q, Displays T q

/-- The divide step returns, at every step of QMC from the quartet trees `Q`, a cut with the property
`P`: the steps are those of a finite run. -/
inductive EveryStep (divide : Divide)
    (P : ∀ {U : Type} [Fintype U] [DecidableEq U], Finset (QuartetTree U) → Finset U → Prop) :
    ∀ (U : Type) [Fintype U] [DecidableEq U], Finset (QuartetTree U) → Prop
  | empty {U : Type} [Fintype U] [DecidableEq U] {Q : Finset (QuartetTree U)} :
      Q = ∅ → EveryStep divide P U Q
  | step {U : Type} [Fintype U] [DecidableEq U] {Q : Finset (QuartetTree U)} {E : Finset U} :
      divide Q = some E → P Q E → EveryStep divide P (Option E) (subQuartets E Q) →
      EveryStep divide P (Option (Eᶜ : Finset U)) (subQuartets Eᶜ Q) → EveryStep divide P U Q

/-- The **Claim** (`claim`), for any divide step. Suppose the set of quartets is consistent with some
tree `T`, and the algorithm QMC finds at every step a split consistent with the input set of quartets
(for that step). Then it returns a tree consistent with the primal input of quartets. -/
theorem claim_divide (divide : Divide) {Q : Finset (QuartetTree V)}
    (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q)
    (hsteps : EveryStep divide SplitConsistent V Q) :
    ∃ T, qmc divide Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q := by
  sorry

/-- The **Claim** (`claim`). Suppose the set of quartets is consistent with some tree `T`, and the
algorithm QMC finds at every step a split consistent with the input set of quartets (for that step).
Then it returns a tree consistent with the primal input of quartets. -/
theorem claim (maxCut : MaxCutProc) (ε : ℝ) {Q : Finset (QuartetTree V)}
    (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q)
    (hsteps : EveryStep (pmcDivide maxCut ε) SplitConsistent V Q) :
    ∃ T, qmcPMC maxCut ε Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q := by
  sorry

end Qmc
