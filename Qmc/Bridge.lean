module

public import Qmc.Defs
public import Qmc.Algorithm
public import Qmc.MRP

/-!
# The definitions of the Challenge are those of the library

`Qmc/Defs.lean` restates, in Mathlib's vocabulary, the definitions of `Phylogenetics` and of this
library that the Challenge uses (`Qmc.Model`). They are copies, and most agree by unfolding
(`rfl`). Three need a proof: QMC's recursion (`qmcAux_eq`), compiled twice; the inductive `EveryStep`;
and the structure `IsPhylogeneticTree`.
-/

@[expose] public noncomputable section

namespace Qmc.Bridge

open Finset Phylogenetics Phylogenetics.Amalgamation

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem quartetTree_eq : Model.QuartetTree V = QuartetTree V := rfl

theorem isUnrootedTree_eq : @Model.IsUnrootedTree V _ _ = @IsUnrootedTree V _ _ := rfl

omit [Fintype V] in
theorem displays_eq (T : Finset (Finset V)) : Model.Displays T = Displays T := rfl

theorem good_eq : @Model.good V _ _ = @Qmc.good V _ _ := rfl

theorem bad_eq : @Model.bad V _ _ = @Qmc.bad V _ _ := rfl

theorem weights_eq : @Model.weights V _ _ = @Qmc.weights V _ _ := rfl

theorem ratioStar_eq : @Model.ratioStar V _ _ = @Qmc.ratioStar V _ _ := rfl

theorem goodEdgeCount_eq : @Model.goodEdgeCount V _ _ = @Qmc.goodEdgeCount V _ _ := rfl

theorem pmc_eq : @Model.pmc V _ _ = @Qmc.pmc V _ _ := rfl

theorem conquer_eq : @Model.conquer V _ _ = @Amalgamation.conquer V _ _ := rfl

theorem starTree_eq : @Model.starTree V _ _ = @Amalgamation.starTree V _ _ := rfl

end Graph

section Algorithm

theorem subQuartets_eq {V : Type} [Fintype V] [DecidableEq V] (E : Finset V)
    (Q : Finset (QuartetTree V)) : Model.subQuartets E Q = Qmc.subQuartets E Q := rfl

/-- QMC's recursion in the Challenge's definitions is the library's. -/
theorem qmcAux_eq (divide : Divide) (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (Q : Finset (QuartetTree V)) : Model.qmcAux divide n Q = Qmc.qmcAux divide n Q := by
  sorry

theorem qmc_eq (divide : Divide) {V : Type} [Fintype V] [DecidableEq V]
    (Q : Finset (QuartetTree V)) : Model.qmc divide Q = Qmc.qmc divide Q :=
  qmcAux_eq divide _ Q

theorem qmcPMC_eq (maxCut : MaxCutProc) (ε : ℝ) {V : Type} [Fintype V] [DecidableEq V]
    (Q : Finset (QuartetTree V)) : Model.qmcPMC maxCut ε Q = Qmc.qmcPMC maxCut ε Q :=
  qmcAux_eq _ _ Q

/-- The Challenge's `EveryStep` is the library's. -/
theorem everyStep_iff (divide : Divide)
    (P : ∀ {U : Type} [Fintype U] [DecidableEq U], Finset (QuartetTree U) → Finset U → Prop)
    {V : Type} [Fintype V] [DecidableEq V] (Q : Finset (QuartetTree V)) :
    Model.EveryStep divide P V Q ↔ Qmc.EveryStep divide P V Q := by
  sorry

end Algorithm

section Parsimony

variable {W X : Type*} [Fintype W] [DecidableEq W]

/-- The Challenge's phylogenetic trees are the library's. -/
theorem isPhylogeneticTree_iff {T : SimpleGraph W} [DecidableRel T.Adj] {φ : X → W} :
    Model.IsPhylogeneticTree T φ ↔ Qmc.IsPhylogeneticTree T φ := by
  sorry

theorem parsimonyScore_eq (T : SimpleGraph W) [DecidableRel T.Adj] (φ : X → W)
    (χ : X → Option Bool) : Model.parsimonyScore T φ χ = T.parsimonyScore φ χ := rfl

variable [DecidableEq X]

omit [Fintype W] [DecidableEq W] in
theorem satisfiesQuartet_eq (T : SimpleGraph W) (φ : X → W) :
    Model.SatisfiesQuartet T φ = Qmc.SatisfiesQuartet T φ := rfl

theorem mrpCharacter_eq : @Model.mrpCharacter X _ = @Qmc.mrpCharacter X _ := rfl

theorem mrpScore_eq (T : SimpleGraph W) [DecidableRel T.Adj] (φ : X → W) :
    Model.mrpScore T φ = Qmc.mrpScore T φ := rfl

end Parsimony

end Qmc.Bridge
