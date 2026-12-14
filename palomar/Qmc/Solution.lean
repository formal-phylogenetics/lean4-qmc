module

public import Qmc.Defs
public import Qmc.Bridge
public import Qmc.ShortQuartets
public import Qmc.Evaluation

/-! # QMC (Snir, Rao 2010): the proofs of the statements of record

Restates each theorem of `Qmc.Challenge` word for word, in the namespace `QmcChallenge`, and proves
it from the library (formalize-math-paper, Phase 6). It is the entry point of the library. -/

public section

namespace QmcChallenge

open Finset Qmc.Model
open scoped Classical

/-- **Observation 1** (Snir, Rao 2010, p. 706). -/
theorem observation1 {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (q : QuartetTree V) :
    (Satisfies S q → goodIn q S = 4 ∧ badIn q S = 0) ∧
      (Defers S q → goodIn q S = 2 ∧ badIn q S = 1) ∧
      (Violates S q → goodIn q S = 2 ∧ badIn q S = 2) := by
  exact Qmc.observation1 S q

/-- **Observation 2** (p. 708). -/
theorem observation2 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)} {α : ℝ}
    (hα : 0 < α) {S' : Finset V} (hS' : 0 < bad Q S') (hρ : α < edgeRatio Q S') {S : Finset V}
    (hS : IsMaxCut (weights Q α) S) :
    cutWeight (weights Q α) ∅ < cutWeight (weights Q α) S := by
  exact Qmc.observation2 hα hS' hρ hS

/-- **Observation 3** (p. 708). -/
theorem observation3 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)} {α : ℝ}
    {S' : Finset V} (hS' : 0 < bad Q S') (hρ : edgeRatio Q S' < α) :
    cutWeight (weights Q α) S' < cutWeight (weights Q α) ∅ := by
  exact Qmc.observation3 hS' hρ

/-- **Corollary 1** (p. 708). -/
theorem corollary1 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (hnp : ¬ HasPerfectCut Q) {C : Finset V} (hC : IsNonemptyCut C)
    (huniq : ∀ S, IsNonemptyCut S → S ≠ C → S ≠ Cᶜ → edgeRatio Q S < edgeRatio Q C) :
    ∃ α₀ < edgeRatio Q C, ∀ α, α₀ < α → α < edgeRatio Q C →
      ∀ S, IsMaxCut (weights Q α) S → S = C ∨ S = Cᶜ := by
  exact Qmc.corollary1 hnp hC huniq

/-- **Observation 4** (p. 708). -/
theorem observation4 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (hcov : Covers Q) {S : Finset V} (hS : IsSingletonCut S) :
    0 < bad Q S ∧ edgeRatio Q S = 2 := by
  exact Qmc.observation4 hcov hS

/-- **Corollary 2** (p. 708). -/
theorem corollary2 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (hcov : Covers Q) {r : ℝ} (hr : ratioStar Q = some r) : 2 ≤ r := by
  exact Qmc.corollary2 hcov hr

/-- **Observation 5** (p. 708). -/
theorem observation5 {V : Type*} [Fintype V] [DecidableEq V] (Q : Finset (QuartetTree V))
    (h2 : 2 ≤ Fintype.card V) :
    goodEdgeCount Q = 4 * Q.card ∧
      ((∃ r, ratioStar Q = some r ∧ r ≤ goodEdgeCount Q) ↔ ¬ HasPerfectCut Q) := by
  exact ⟨Qmc.goodEdgeCount_eq Q, Qmc.observation5 h2⟩

/-- **Observation 6** (p. 708-709). -/
theorem observation6 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)} {α : ℝ}
    (hα : 4 * (Q.card : ℝ) < α) {S : Finset V} (hS : IsNonemptyCut S)
    (hmax : IsMaxCut (weights Q α) S) : IsPerfect Q S ∧ HasPerfectCut Q := by
  exact Qmc.observation6 hα hS hmax

/-- **Observation 7** (p. 709), for `0 < ε < 1`. -/
theorem observation7 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {r : ℝ} (hr : ratioStar Q = some r) :
    ∃ C, (pmc Q maxCut ε).1 = some C ∧ IsNonemptyCut C ∧ 0 < bad Q C ∧
      |edgeRatio Q C - r| < ε := by
  exact Qmc.observation7 maxCut hmc hε hε1 hr

/-- Observation 7 (p. 709) fails for `ε ≥ 1`. -/
theorem observation7_false :
    ∃ (Q : Finset (QuartetTree (Fin 4))) (maxCut : (Fin 4 → Fin 4 → ℝ) → Finset (Fin 4)),
      (∀ W, IsMaxCut W (maxCut W)) ∧ ratioStar Q = some 2 ∧
      ∀ ε : ℝ, 1 ≤ ε → (pmc Q maxCut ε).1 = none := by
  exact ⟨Qmc.Examples.q3, Qmc.Examples.emptyFirstMaxCut, Qmc.Examples.observation7_false.2.1,
    Qmc.Examples.observation7_false.1, Qmc.Examples.observation7_false.2.2⟩

/-- **Corollary 3** (p. 709). -/
theorem corollary3 {V : Type*} [Fintype V] [DecidableEq V] {Q : Finset (QuartetTree V)}
    (maxCut : (V → V → ℝ) → Finset V)
    (hmc : ∀ α, 0 < α → IsMaxCut (weights Q α) (maxCut (weights Q α)))
    {ε : ℝ} (hε : 0 < ε) (hQ : Q.Nonempty) :
    ((pmc Q maxCut ε).2 : ℝ) ≤ 2 * Real.logb 2 Q.card + Real.logb 2 (max 1 (1 / ε)) + 6 := by
  exact Qmc.corollary3 maxCut hmc hε hQ

/-- There are always nonsingleton cuts with ratio at least 2 (p. 710). -/
theorem exists_nonsingleton {V : Type*} [Fintype V] [DecidableEq V] (h4 : 4 ≤ Fintype.card V)
    {Q : Finset (QuartetTree V)} (hQ : Q.Nonempty) :
    ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ 2 * bad Q S ≤ good Q S ∧ 0 < good Q S := by
  exact Qmc.exists_nonsingleton h4 hQ

/-- Assuming nonsingleton cuts are found, QMC terminates (p. 710). -/
theorem terminates {V : Type} [Fintype V] [DecidableEq V] (divide : Divide)
    (hdiv : ∀ {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U)), Q.Nonempty →
      ∃ E, divide Q = some E ∧ 2 ≤ E.card ∧ 2 ≤ Eᶜ.card)
    (Q : Finset (QuartetTree V)) : (qmc divide Q).isSome := by
  exact (congrArg (fun o => o.isSome = true) (Qmc.Bridge.qmc_eq divide Q)).mpr
    (Qmc.terminates divide hdiv Q)

/-- The **Claim** (p. 710). -/
theorem claim {V : Type} [Fintype V] [DecidableEq V] (maxCut : MaxCutProc) (ε : ℝ)
    {Q : Finset (QuartetTree V)} (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q)
    (hsteps : EveryStep (pmcDivide maxCut ε) SplitConsistent V Q) :
    ∃ T, qmcPMC maxCut ε Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q := by
  obtain ⟨T, hT, h1, h2⟩ :=
    Qmc.claim maxCut ε hcons ((Qmc.Bridge.everyStep_iff _ _ Q).1 hsteps)
  exact ⟨T, (Qmc.Bridge.qmcPMC_eq maxCut ε Q).trans hT, h1, h2⟩

/-- **Observation 8** (p. 712). -/
theorem observation8 {W X : Type*} [Fintype W] [DecidableEq W] [DecidableEq X]
    {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W} (hT : IsPhylogeneticTree T φ)
    (q : QuartetTree X) :
    parsimonyScore T φ (mrpCharacter q) = if SatisfiesQuartet T φ q then 1 else 2 := by
  exact Qmc.observation8 (Qmc.Bridge.isPhylogeneticTree_iff.1 hT) q

/-- The MRP score on a quartet input is the maximum quartet consistency score (p. 712). -/
theorem mrpScore_eq {W X : Type*} [Fintype W] [DecidableEq W] [DecidableEq X]
    {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W} (hT : IsPhylogeneticTree T φ)
    (Q : Finset (QuartetTree X)) :
    mrpScore T φ Q + (Q.filter (SatisfiesQuartet T φ)).card = 2 * Q.card := by
  exact Qmc.mrpScore_eq (Qmc.Bridge.isPhylogeneticTree_iff.1 hT) Q

/-- Fig. 4 (p. 707), a compared theorem: the cut `{1,2,5} | {3,4}` of the graph of the quartet trees
12|34 and 13|45 has six good and two bad edges. -/
theorem fig4 :
    good ({⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩,
        ⟨{{0, 2}, {3, 4}}, by unfold IsQuartetTree; decide⟩} : Finset (QuartetTree (Fin 5)))
        {0, 1, 4} = 6 ∧
      bad ({⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩,
        ⟨{{0, 2}, {3, 4}}, by unfold IsQuartetTree; decide⟩} : Finset (QuartetTree (Fin 5)))
        {0, 1, 4} = 2 := by
  exact ⟨Qmc.Examples.fig4_cut.2.2.1, Qmc.Examples.fig4_cut.2.2.2⟩

end QmcChallenge

end
