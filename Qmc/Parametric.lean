module

public import Qmc.Ratio
public import Qmc.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Parametric MaxCut (Snir, Rao 2010, Section 2.4, p. 709)

The algorithm `Parametric MaxCut (G(Q))`:

1. `α ← 2`;
2. while `α ≤ |E_g|`: (a) weigh good edges `1` and bad edges `-α`; (b) `C ← MaxCut(G, w)`; (c) if
   `C` is the empty cut, go to 3 (`α` is too high); (d) `α ← 2α`;
3. if `α > |E_g|`, return the perfect cut found;
4. `b_u ← α`; 5. `b_l ← α/2`;
6. while `b_u - b_l > ε`: (a) `α ← (b_u + b_l)/2`; (b) weigh the edges; (c) `C ← MaxCut(G, w)`;
   (d) if `C` is the empty cut, `b_u ← α`; (e) else `b_l ← α`.

The listing has no return statement after step 6: the algorithm returns the last nonempty cut found,
which Observation 7 describes. The algorithm is `Qmc.Model.parametricMaxCut`, in the definitions that
the Challenge shares (`Qmc/Defs.lean`): MaxCut is a parameter `mc : ℝ → Finset V`, the cut it
returns for the ratio `α` on the fixed graph, and each loop is a recursion that stops by the loop's
own condition (`Qmc.Model.doubling`, `Qmc.Model.bisection`); the result also counts the calls to
MaxCut, for Corollary 3. `pmc` runs it on `G(Q)` with any procedure `maxCut` for MaxCut on weighted
graphs.

* **Observation 7** (`observation7`): with an exact MaxCut, the cut returned has `|ρ(C) - ρ*| < ε`,
  for `0 < ε < 1`. For `ε ≥ 1` it can return no cut at all (`Qmc.Examples.observation7_false`).
* **Corollary 3** (`corollary3`): MaxCut is called `O(log |Q|)` times, for a fixed `ε`.
-/

@[expose] public noncomputable section

namespace Qmc

open Finset Phylogenetics Phylogenetics.Amalgamation
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}

/-- Parametric MaxCut on `G(Q)`, with the procedure `maxCut` for MaxCut on weighted graphs. -/
def pmc (Q : Finset (QuartetTree V)) (maxCut : (V → V → ℝ) → Finset V) (ε : ℝ) :
    Option (Finset V) × ℕ :=
  Model.parametricMaxCut (fun α => maxCut (weights Q α)) (goodEdgeCount Q) ε

/-- **Observation 7** (`obs:7`). If MaxCut at steps 2b and 6c returns the maximum cut in `G`, the
algorithm above returns a cut `C` with `|ρ(C) - ρ*| < ε`. For `0 < ε < 1`, and when `ρ*` is defined
(no perfect cut); the cut returned is nonempty and has a bad edge, so that `ρ(C)` is defined. For
`ε ≥ 1` no cut may be returned (`Qmc.Examples.observation7_false`). -/
theorem observation7 (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {r : ℝ} (hr : ratioStar Q = some r) :
    ∃ C, (pmc Q maxCut ε).1 = some C ∧ IsNonemptyCut C ∧ 0 < bad Q C ∧
      |edgeRatio Q C - r| < ε := by
  sorry

/-- **Corollary 3** (`cor:3`). If the MaxCut at steps 2b and 6c returns the maximum cut in `G`, then
it is invoked `O(log |Q|)` times for every search: at most
`2 log₂ |Q| + log₂ (max 1 (1/ε)) + 6` times, which is `O(log |Q|)` for a fixed `ε`
(`corollary3_isBigO`). The bound holds for every MaxCut. -/
theorem corollary3 (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hQ : Q.Nonempty) :
    ((pmc Q maxCut ε).2 : ℝ) ≤ 2 * Real.logb 2 Q.card + Real.logb 2 (max 1 (1 / ε)) + 6 := by
  sorry

/-- `cor:3`, as `O(log |Q|)` for a fixed `ε`: a constant `K` bounds the calls by `K (1 + log₂ |Q|)`
for every set of quartet trees on every finite set of taxa. -/
theorem corollary3_isBigO {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (U : Type) [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U))
      (maxCut : (U → U → ℝ) → Finset U),
      (∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α))) → Q.Nonempty →
      ((pmc Q maxCut ε).2 : ℝ) ≤ K * (1 + Real.logb 2 Q.card) := by
  sorry

end Qmc
