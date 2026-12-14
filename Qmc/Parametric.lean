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

/-! ### Maximum cuts for a ratio `α` -/

/-- A cut that is not a nonempty cut (`∅` or every taxon) has no edge: it weighs `0`. -/
theorem cutWeight_of_not_isNonemptyCut (W : V → V → ℝ) {S : Finset V} (hS : ¬ IsNonemptyCut S) :
    cutWeight W S = 0 := by
  unfold IsNonemptyCut at hS
  rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hS
  rcases hS with h | h <;> simp [cutWeight, h]

/-- When `ρ*` is defined, `G(Q)` has no perfect cut. -/
theorem not_hasPerfectCut_of_ratioStar {r : ℝ} (hr : ratioStar Q = some r) :
    ¬ HasPerfectCut Q := by
  unfold ratioStar at hr
  split_ifs at hr with hc
  exact hc.2

/-- Observation 2 at a cut that is not a nonempty cut: if MaxCut at `α > 0` returns `∅` or every
taxon, every cut with a bad edge has ratio at most `α`. -/
theorem edgeRatio_le_of_isMaxCut_of_not_isNonemptyCut {α : ℝ} (hα : 0 < α) {S : Finset V}
    (hS : IsMaxCut (weights Q α) S) (hne : ¬ IsNonemptyCut S) {S' : Finset V}
    (hS' : 0 < bad Q S') : edgeRatio Q S' ≤ α := by
  by_contra h
  have h2 := observation2 hα hS' (not_le.1 h) hS
  rw [cutWeight_of_not_isNonemptyCut _ hne, cutWeight_empty] at h2
  exact lt_irrefl _ h2

/-- Observation 3 at a maximum cut: a maximum cut for `α` with a bad edge has ratio at least `α`,
or it would weigh less than the empty cut. -/
theorem le_edgeRatio_of_isMaxCut {α : ℝ} {S : Finset V} (hS : IsMaxCut (weights Q α) S)
    (hb : 0 < bad Q S) : α ≤ edgeRatio Q S := by
  by_contra h
  exact not_le.2 (observation3 hb (not_le.1 h)) (hS ∅)

/-- Observation 2 at a maximum cut: if a cut with a bad edge has ratio above `α > 0`, so has every
maximum cut for `α` with a bad edge, which weighs more than the empty cut. -/
theorem lt_edgeRatio_of_isMaxCut {α : ℝ} (hα : 0 < α) {S' : Finset V} (hS' : 0 < bad Q S')
    (hρ : α < edgeRatio Q S') {S : Finset V} (hS : IsMaxCut (weights Q α) S) (hb : 0 < bad Q S) :
    α < edgeRatio Q S := by
  have h := observation2 hα hS' hρ hS
  rw [cutWeight_empty, cutWeight_weights, objective_eq_edgeRatio α hb] at h
  exact sub_pos.1 (pos_of_mul_pos_left h (Nat.cast_nonneg _))

/-- When `ρ*` is defined, a nonempty maximum cut for a ratio `α > 2|Q|` has one bad edge, and its
ratio is `ρ*`. It weighs at least as much as the empty cut, so it has at least `α` good edges per bad
edge, and it has at most `4|Q|` good edges; the same bound gives `C*` one bad edge, and the maximum
cut has at least as many good edges as `C*`. -/
theorem bad_eq_one_and_edgeRatio_eq_of_isMaxCut {r : ℝ} (hr : ratioStar Q = some r) {α : ℝ}
    (hα : 2 * (Q.card : ℝ) < α) {S : Finset V} (hS : IsMaxCut (weights Q α) S)
    (hne : IsNonemptyCut S) : bad Q S = 1 ∧ edgeRatio Q S = r := by
  have hnp := not_hasPerfectCut_of_ratioStar hr
  obtain ⟨C, hC, hCr⟩ := exists_isRatioOptimal_of_ratioStar hr
  have hb := pos_bad_of_not_hasPerfectCut hnp hne
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  have h0 : 0 ≤ (good Q S : ℝ) - α * bad Q S := by
    have := hS ∅
    rwa [cutWeight_empty, cutWeight_weights] at this
  have hgS : (good Q S : ℝ) ≤ 4 * Q.card := by exact_mod_cast good_le Q S
  have hgC : (good Q C : ℝ) ≤ 4 * Q.card := by exact_mod_cast good_le Q C
  have hbS : bad Q S = 1 := by
    by_contra h
    have h2 : (2 : ℝ) ≤ bad Q S := by exact_mod_cast (show 2 ≤ bad Q S by omega)
    nlinarith
  have hρS : edgeRatio Q S = good Q S := by simp [edgeRatio, hbS]
  have hSC : edgeRatio Q S ≤ r := hCr ▸ hC.2.2 S hne hb
  have hαS : α ≤ edgeRatio Q S := le_edgeRatio_of_isMaxCut hS hb
  have hbC : bad Q C = 1 := by
    by_contra h
    have h2 : (2 : ℝ) ≤ bad Q C := by exact_mod_cast (show 2 ≤ bad Q C by have := hC.2.1; omega)
    have hρC : edgeRatio Q C * bad Q C = good Q C := by
      unfold edgeRatio
      field_simp
    have hρ0 : 0 ≤ edgeRatio Q C := by linarith
    nlinarith
  have hρC : edgeRatio Q C = good Q C := by simp [edgeRatio, hbC]
  have hw := hS C
  rw [cutWeight_weights, cutWeight_weights] at hw
  unfold objective at hw
  rw [hbS, hbC] at hw
  refine ⟨hbS, le_antisymm hSC ?_⟩
  rw [← hCr, hρC, hρS]
  push_cast at hw
  linarith

/-! ### The two loops -/

/-- Step 2 of Parametric MaxCut: the doubling ends at some `α > 0`, either with nothing found and
`α = 2`, or with the nonempty cut that MaxCut returned at `α/2 ≤ |E_g|`; if it ends with
`α ≤ |E_g|`, MaxCut at `α` returned a cut that is not a nonempty cut. -/
theorem doubling_spec (mc : ℝ → Finset V) (Eg : ℝ) {α : ℝ} {found : Option (Finset V)}
    {calls : ℕ} (hα : 0 < α)
    (h : (found = none ∧ α = 2) ∨
      (α / 2 ≤ Eg ∧ found = some (mc (α / 2)) ∧ IsNonemptyCut (mc (α / 2)))) :
    0 < (Model.doubling mc Eg α found calls).α ∧
      (((Model.doubling mc Eg α found calls).found = none ∧
          (Model.doubling mc Eg α found calls).α = 2) ∨
        ((Model.doubling mc Eg α found calls).α / 2 ≤ Eg ∧
          (Model.doubling mc Eg α found calls).found =
            some (mc ((Model.doubling mc Eg α found calls).α / 2)) ∧
          IsNonemptyCut (mc ((Model.doubling mc Eg α found calls).α / 2)))) ∧
      ((Model.doubling mc Eg α found calls).α ≤ Eg →
        ¬ IsNonemptyCut (mc (Model.doubling mc Eg α found calls).α)) := by
  induction α, found, calls using Model.doubling.induct mc Eg with
  | case1 α found calls hc hne ih =>
    rw [Model.doubling, dite_eq_left hc, ite_eq_left hne]
    refine ih (by linarith) (Or.inr ?_)
    rw [mul_div_cancel_left₀ α two_ne_zero]
    exact ⟨hc.2, rfl, hne⟩
  | case2 α found calls hc hne =>
    rw [Model.doubling, dite_eq_left hc, ite_eq_right hne]
    exact ⟨hα, h, fun _ => hne⟩
  | case3 α found calls hc =>
    rw [Model.doubling, dite_eq_right hc]
    exact ⟨hα, h, fun hle => absurd ⟨hα, hle⟩ hc⟩

/-- Step 2 of Parametric MaxCut calls MaxCut at `α = 2, 4, 8, …`, each time with `α ≤ |E_g|`: after
`k` calls, `2^k ≤ |E_g|`. -/
theorem two_pow_doubling_calls_le (mc : ℝ → Finset V) (Eg : ℝ) {α : ℝ}
    {found : Option (Finset V)} {calls : ℕ} (hα : α = 2 ^ (calls + 1))
    (hc : (2 : ℝ) ^ calls ≤ Eg) :
    (2 : ℝ) ^ (Model.doubling mc Eg α found calls).calls ≤ Eg := by
  induction α, found, calls using Model.doubling.induct mc Eg with
  | case1 α found calls hc' hne ih =>
    rw [Model.doubling, dite_eq_left hc', ite_eq_left hne]
    exact ih (by rw [hα, pow_succ _ (calls + 1)]; ring) (hα ▸ hc'.2)
  | case2 α found calls hc' hne =>
    rw [Model.doubling, dite_eq_left hc', ite_eq_right hne]
    exact hα ▸ hc'.2
  | case3 α found calls hc' =>
    rw [Model.doubling, dite_eq_right hc']
    exact hc

/-- Step 6 of Parametric MaxCut halves the interval `[b_l, b_u]` at each call to MaxCut and stops
once it is at most `ε` wide: from a width at most `2^n ε`, it calls MaxCut at most `n` times. -/
theorem bisection_calls_le (mc : ℝ → Finset V) (ε : ℝ) (n : ℕ) :
    ∀ {bu bl : ℝ} {found : Option (Finset V)} {calls : ℕ}, bu - bl ≤ 2 ^ n * ε →
      (Model.bisection mc ε bu bl found calls).2 ≤ calls + n := by
  induction n with
  | zero =>
    intro bu bl found calls h
    rw [Model.bisection, dite_eq_right (fun h' => by rw [pow_zero, one_mul] at h; linarith [h'.2])]
    simp
  | succ n ih =>
    intro bu bl found calls h
    rw [pow_succ] at h
    rw [Model.bisection]
    split_ifs with h1 h2
    · exact (ih (by linarith)).trans (by omega)
    · exact (ih (by linarith)).trans (by omega)
    · simp

/-- Step 6 of Parametric MaxCut, with an exact MaxCut, when `ρ*` is defined: if the cut found is a
nonempty maximum cut for `b_l > 0` and `ρ* ≤ b_u`, the bisection returns a nonempty cut with a bad
edge whose ratio is within `ε` of `ρ*`. At each step, a nonempty cut at the midpoint becomes the cut
found and raises `b_l`, and any other cut lowers `b_u`, which stays at least `ρ*` (Observation 2).
Once the interval is at most `ε` wide, the cut found has ratio at least `b_l` (Observation 3), above
`b_l` if `ρ* > b_l` (Observation 2), and at most `ρ*`. -/
theorem bisection_spec (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : ratioStar Q = some r) {bu bl : ℝ}
    {found : Option (Finset V)} {calls : ℕ} (hbl : 0 < bl) (hbu : r ≤ bu)
    (hfound : ∃ C, found = some C ∧ IsNonemptyCut C ∧ IsMaxCut (weights Q bl) C) :
    ∃ C, (Model.bisection (fun α => maxCut (weights Q α)) ε bu bl found calls).1 = some C ∧
      IsNonemptyCut C ∧ 0 < bad Q C ∧ |edgeRatio Q C - r| < ε := by
  have hnp := not_hasPerfectCut_of_ratioStar hr
  obtain ⟨Cs, hCs, hCsr⟩ := exists_isRatioOptimal_of_ratioStar hr
  induction bu, bl, found, calls using
    Model.bisection.induct (fun α => maxCut (weights Q α)) ε with
  | case1 bu bl found calls hc hne ih =>
    rw [Model.bisection, dite_eq_left hc, ite_eq_left hne]
    exact ih (by linarith [hc.2]) hbu ⟨_, rfl, hne, hmc _ (by linarith [hc.2])⟩
  | case2 bu bl found calls hc hne ih =>
    rw [Model.bisection, dite_eq_left hc, ite_eq_right hne]
    refine ih hbl ?_ hfound
    rw [← hCsr]
    exact edgeRatio_le_of_isMaxCut_of_not_isNonemptyCut (by linarith [hc.2])
      (hmc _ (by linarith [hc.2])) hne hCs.2.1
  | case3 bu bl found calls hc =>
    rw [Model.bisection, dite_eq_right hc]
    obtain ⟨C, rfl, hne, hmax⟩ := hfound
    have hw : bu - bl ≤ ε := by
      by_contra h
      exact hc ⟨hε, not_le.1 h⟩
    have hb := pos_bad_of_not_hasPerfectCut hnp hne
    have h1 : bl ≤ edgeRatio Q C := le_edgeRatio_of_isMaxCut hmax hb
    have h2 : edgeRatio Q C ≤ r := hCsr ▸ hCs.2.2 C hne hb
    refine ⟨C, rfl, hne, hb, abs_sub_lt_iff.2 ⟨by linarith, ?_⟩⟩
    rcases lt_or_ge bl r with h | h
    · have h3 := lt_edgeRatio_of_isMaxCut hbl hCs.2.1 (hCsr ▸ h) hmax hb
      linarith
    · linarith

/-- **Observation 7** (`obs:7`). If MaxCut at steps 2b and 6c returns the maximum cut in `G`, the
algorithm above returns a cut `C` with `|ρ(C) - ρ*| < ε`. For `0 < ε < 1`, and when `ρ*` is defined
(no perfect cut); the cut returned is nonempty and has a bad edge, so that `ρ(C)` is defined. For
`ε ≥ 1` no cut may be returned (`Qmc.Examples.observation7_false`).

The proof follows the paper's: the doubling brackets `ρ*` (Observations 2 and 3, with Corollary 2 for
the lower end), and the bisection ends with an interval of width at most `ε` holding a nonempty cut.
Departure from the paper: the paper takes the upper end of the search from Observation 6, and step 3
returns "the perfect cut found"; but that cut was found at `α ≤ |E_g|`, where Observation 6 says
nothing, and it can have a bad edge (`Qmc.Examples.step3_not_perfect`). For the runs that end at
step 3 the proof shows instead that every cut of nonnegative weight at the last `α` has one bad edge,
as does a cut of ratio `ρ*`, so that the returned cut has ratio `ρ*`. When the first MaxCut, at
`α = 2`, returns the empty cut, there is no nonempty cut in the interval `[1, 2]` yet; `ρ* = 2` by
Corollary 2, and with `ε < 1` the first midpoint, `3/2`, gives one. -/
theorem observation7 (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {r : ℝ} (hr : ratioStar Q = some r) :
    ∃ C, (pmc Q maxCut ε).1 = some C ∧ IsNonemptyCut C ∧ 0 < bad Q C ∧
      |edgeRatio Q C - r| < ε := by
  have hnp := not_hasPerfectCut_of_ratioStar hr
  obtain ⟨Cs, hCs, hCsr⟩ := exists_isRatioOptimal_of_ratioStar hr
  have hr2 : 2 ≤ r := corollary2 hr
  have hEg : goodEdgeCount Q = 4 * Q.card := goodEdgeCount_eq Q
  have hQ1 : (1 : ℝ) ≤ Q.card := by
    exact_mod_cast (nonempty_of_sum_ne_zero hCs.2.1.ne').card_pos
  -- MaxCut at `α > 0` returns a cut that is not a nonempty cut only if `ρ* ≤ α`.
  have hF : ∀ α, 0 < α → ¬ IsNonemptyCut (maxCut (weights Q α)) → r ≤ α := fun α hα hne => by
    rw [← hCsr]
    exact edgeRatio_le_of_isMaxCut_of_not_isNonemptyCut hα (hmc α hα) hne hCs.2.1
  obtain ⟨hsα, hinv, hstop⟩ := doubling_spec (fun α => maxCut (weights Q α)) (goodEdgeCount Q)
    (found := none) (calls := 0) two_pos (Or.inl ⟨rfl, rfl⟩)
  unfold pmc Model.parametricMaxCut
  dsimp only
  set s := Model.doubling (fun α => maxCut (weights Q α)) (goodEdgeCount Q) 2 none 0
  split_ifs with hB
  · -- Step 3: the doubling ends above `|E_g|`.
    rcases hinv with ⟨-, h2⟩ | ⟨-, hfound, hne⟩
    · rw [h2, hEg] at hB
      linarith
    · obtain ⟨hbad, hρ⟩ := bad_eq_one_and_edgeRatio_eq_of_isMaxCut hr (α := s.α / 2)
        (by rw [hEg] at hB; linarith) (hmc _ (by linarith)) hne
      exact ⟨_, hfound, hne, by rw [hbad]; exact one_pos, by rw [hρ, sub_self, abs_zero]; exact hε⟩
  · -- Steps 4-6: the doubling ends at an empty cut, at `α ≥ ρ*`.
    have hrα := hF _ hsα (hstop (not_lt.1 hB))
    rcases hinv with ⟨hfn, h2⟩ | ⟨-, hfound, hne⟩
    · -- MaxCut at `α = 2` returned an empty cut: `ρ* = 2`, and the first midpoint is `3/2 < ρ*`.
      rw [hfn, h2]
      rw [h2] at hrα
      rw [Model.bisection, dite_eq_left ⟨hε, by linarith⟩]
      have hm : IsNonemptyCut (maxCut (weights Q ((2 + 2 / 2) / 2))) := by
        by_contra hne
        have := hF _ (by norm_num) hne
        linarith
      rw [ite_eq_left (c := Model.IsNonemptyCut _) hm]
      exact bisection_spec maxCut hmc hε hr (by norm_num) hrα ⟨_, rfl, hm, hmc _ (by norm_num)⟩
    · exact bisection_spec maxCut hmc hε hr (by linarith) hrα ⟨_, hfound, hne, hmc _ (by linarith)⟩

/-- `obs:7`, at every precision: when the first MaxCut, at `α = 2`, returns a nonempty cut, the
conclusion of Observation 7 holds for every `ε > 0`. Observation 7 can fail only when that cut is
empty, which forces `ρ* = 2` (`Qmc.Examples.observation7_false`). The proof is that of
`observation7`, whose only use of `ε < 1` is in that case. -/
theorem observation7_of_isNonemptyCut (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    (hfirst : IsNonemptyCut (maxCut (weights Q 2)))
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : ratioStar Q = some r) :
    ∃ C, (pmc Q maxCut ε).1 = some C ∧ IsNonemptyCut C ∧ 0 < bad Q C ∧
      |edgeRatio Q C - r| < ε := by
  have hnp := not_hasPerfectCut_of_ratioStar hr
  obtain ⟨Cs, hCs, hCsr⟩ := exists_isRatioOptimal_of_ratioStar hr
  have hEg : goodEdgeCount Q = 4 * Q.card := goodEdgeCount_eq Q
  have hF : ∀ α, 0 < α → ¬ IsNonemptyCut (maxCut (weights Q α)) → r ≤ α := fun α hα hne => by
    rw [← hCsr]
    exact edgeRatio_le_of_isMaxCut_of_not_isNonemptyCut hα (hmc α hα) hne hCs.2.1
  obtain ⟨hsα, hinv, hstop⟩ := doubling_spec (fun α => maxCut (weights Q α)) (goodEdgeCount Q)
    (found := none) (calls := 0) two_pos (Or.inl ⟨rfl, rfl⟩)
  unfold pmc Model.parametricMaxCut
  dsimp only
  set s := Model.doubling (fun α => maxCut (weights Q α)) (goodEdgeCount Q) 2 none 0
  split_ifs with hB
  · rcases hinv with ⟨-, h2⟩ | ⟨-, hfound, hne⟩
    · rw [h2, hEg] at hB
      have hQ1 : (1 : ℝ) ≤ Q.card := by
        exact_mod_cast (nonempty_of_sum_ne_zero hCs.2.1.ne').card_pos
      linarith
    · obtain ⟨hbad, hρ⟩ := bad_eq_one_and_edgeRatio_eq_of_isMaxCut hr (α := s.α / 2)
        (by rw [hEg] at hB; linarith) (hmc _ (by linarith)) hne
      exact ⟨_, hfound, hne, by rw [hbad]; exact one_pos, by rw [hρ, sub_self, abs_zero]; exact hε⟩
  · have hrα := hF _ hsα (hstop (not_lt.1 hB))
    rcases hinv with ⟨-, h2⟩ | ⟨-, hfound, hne⟩
    · -- The doubling stopped at its first call, `α = 2`, at an empty cut: excluded.
      have h := hstop (not_lt.1 hB)
      rw [h2] at h
      exact absurd hfirst h
    · exact bisection_spec maxCut hmc hε hr (by linarith) hrα ⟨_, hfound, hne, hmc _ (by linarith)⟩

/-- **Corollary 3** (`cor:3`). If the MaxCut at steps 2b and 6c returns the maximum cut in `G`, then
it is invoked `O(log |Q|)` times for every search: at most
`2 log₂ |Q| + log₂ (max 1 (1/ε)) + 6` times, which is `O(log |Q|)` for a fixed `ε`
(`corollary3_isBigO`). The bound holds for every MaxCut. -/
theorem corollary3 (maxCut : (V → V → ℝ) → Finset V)
    (_hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hQ : Q.Nonempty) :
    ((pmc Q maxCut ε).2 : ℝ) ≤ 2 * Real.logb 2 Q.card + Real.logb 2 (max 1 (1 / ε)) + 6 := by
  have hEg : goodEdgeCount Q = 4 * Q.card := goodEdgeCount_eq Q
  have hQ1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ.card_pos
  have hL : 0 ≤ Real.logb 2 Q.card := Real.logb_nonneg one_lt_two hQ1
  have hM : 0 ≤ Real.logb 2 (max 1 (1 / ε)) := Real.logb_nonneg one_lt_two (le_max_left _ _)
  have hd := two_pow_doubling_calls_le (fun α => maxCut (weights Q α)) (goodEdgeCount Q)
    (α := 2) (found := none) (calls := 0) (by norm_num) (by rw [hEg]; norm_num; linarith)
  unfold pmc Model.parametricMaxCut
  dsimp only
  set s := Model.doubling (fun α => maxCut (weights Q α)) (goodEdgeCount Q) 2 none 0
  -- The doubling calls MaxCut at most `log₂ (4|Q|)` times.
  have hcalls : (s.calls : ℝ) ≤ 2 + Real.logb 2 Q.card := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) (hEg ▸ hd)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Real.logb_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h1
    push_cast at h1
    linarith
  split_ifs with hB
  · dsimp only
    linarith
  · -- The bisection starts with width `α/2 ≤ 2|Q|` and halves it until it is at most `ε`.
    have hle : s.α ≤ 4 * Q.card := hEg ▸ not_lt.1 hB
    have hy : 1 ≤ max 1 (2 * Q.card / ε) := le_max_left _ _
    have hn : (⌈Real.logb 2 (max 1 (2 * Q.card / ε))⌉₊ : ℝ) <
        Real.logb 2 (max 1 (2 * Q.card / ε)) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hy)
    have h2n : max 1 (2 * Q.card / ε) ≤ (2 : ℝ) ^ ⌈Real.logb 2 (max 1 (2 * Q.card / ε))⌉₊ := by
      rw [← Real.rpow_natCast]
      calc max 1 (2 * Q.card / ε) = (2 : ℝ) ^ Real.logb 2 (max 1 (2 * Q.card / ε)) :=
            (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    have hw : s.α - s.α / 2 ≤
        (2 : ℝ) ^ ⌈Real.logb 2 (max 1 (2 * Q.card / ε))⌉₊ * ε := by
      have h1 : 2 * Q.card / ε * ε = 2 * Q.card := div_mul_cancel₀ _ hε.ne'
      have h2 := (le_max_right _ _).trans h2n
      nlinarith
    have hbis := bisection_calls_le (fun α => maxCut (weights Q α)) ε _ (found := s.found)
      (calls := s.calls) hw
    have hy2 : Real.logb 2 (max 1 (2 * Q.card / ε)) ≤
        1 + Real.logb 2 Q.card + Real.logb 2 (max 1 (1 / ε)) := by
      have hm1 : 1 ≤ max 1 (1 / ε) := le_max_left _ _
      have hle' : max 1 (2 * Q.card / ε) ≤ 2 * Q.card * max 1 (1 / ε) := by
        refine max_le (by nlinarith) ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      calc Real.logb 2 (max 1 (2 * Q.card / ε))
          ≤ Real.logb 2 (2 * Q.card * max 1 (1 / ε)) :=
            Real.logb_le_logb_of_le one_lt_two (by linarith) hle'
        _ = 1 + Real.logb 2 Q.card + Real.logb 2 (max 1 (1 / ε)) := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two]
    have hbis' : ((Model.bisection (fun α => maxCut (weights Q α)) ε s.α (s.α / 2) s.found
        s.calls).2 : ℝ) ≤ s.calls + ⌈Real.logb 2 (max 1 (2 * Q.card / ε))⌉₊ := by
      exact_mod_cast hbis
    linarith

/-- `cor:3`, as `O(log |Q|)` for a fixed `ε`: a constant `K` bounds the calls by `K (1 + log₂ |Q|)`
for every set of quartet trees on every finite set of taxa. -/
theorem corollary3_isBigO {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (U : Type) [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U))
      (maxCut : (U → U → ℝ) → Finset U),
      (∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α))) → Q.Nonempty →
      ((pmc Q maxCut ε).2 : ℝ) ≤ K * (1 + Real.logb 2 Q.card) := by
  refine ⟨Real.logb 2 (max 1 (1 / ε)) + 6, fun U _ _ Q maxCut hmc hQ => ?_⟩
  have h := corollary3 maxCut hmc hε hQ
  have hL : 0 ≤ Real.logb 2 Q.card :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hQ.card_pos)
  have hM : 0 ≤ Real.logb 2 (max 1 (1 / ε)) := Real.logb_nonneg one_lt_two (le_max_left _ _)
  nlinarith [mul_nonneg hM hL]

end Qmc
