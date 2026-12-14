module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Nat.Lattice

/-!
# The parsimony score of a character on a labelled graph

A *character* on a set `X` gives each element a state, `true` or `false`, or none (a missing state,
`?`). On a graph `G` whose vertices carry the labels `φ : X → W`, an assignment `f : W → Bool` of
states to the vertices *extends* the character when it agrees with it at every labelled vertex with
a state, and its *changes* are the edges whose ends have different states. The *parsimony score* of
the character is the least number of changes of an assignment that extends it: the small parsimony
problem (W. M. Fitch, *Toward defining the course of evolution: minimum change for a specific tree
topology*, Syst. Zool. 20 (1971) 406-416, for two states; J. A. Hartigan, Biometrics 29 (1973)).
A missing state lets the vertex take either state.

* `SimpleGraph.changes`, `SimpleGraph.Extends`, `SimpleGraph.parsimonyScore`.
* `SimpleGraph.parsimonyScore_le`, `SimpleGraph.exists_parsimonyScore`: the score is attained.
-/

@[expose] public noncomputable section

namespace SimpleGraph

open Finset

variable {W X : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The changes of the assignment of states `f`: the edges of `G` whose ends have different
states. -/
def changes (f : W → Bool) : ℕ :=
  (G.edgeFinset.filter fun e => e.lift ⟨fun u v => f u != f v, fun u v => bne_comm⟩).card

/-- The assignment `f` of states to the vertices extends the character `χ` on the labels `φ`: it
gives each labelled vertex with a state that state. -/
def Extends (φ : X → W) (χ : X → Option Bool) (f : W → Bool) : Prop :=
  ∀ x b, χ x = some b → f (φ x) = b

/-- The parsimony score of the character `χ` on the graph `G` labelled by `φ`: the least number of
changes of an assignment of states that extends `χ`. -/
def parsimonyScore (φ : X → W) (χ : X → Option Bool) : ℕ :=
  sInf {n | ∃ f, Extends φ χ f ∧ G.changes f = n}

variable {G}

/-- An assignment that extends the character has at least as many changes as the score. -/
theorem parsimonyScore_le {φ : X → W} {χ : X → Option Bool} {f : W → Bool}
    (hf : Extends φ χ f) : G.parsimonyScore φ χ ≤ G.changes f := by
  sorry

/-- When the labelling is injective, some assignment extends the character with exactly as many
changes as the score. -/
theorem exists_parsimonyScore {φ : X → W} (hφ : Function.Injective φ) (χ : X → Option Bool) :
    ∃ f, Extends φ χ f ∧ G.changes f = G.parsimonyScore φ χ := by
  sorry

end SimpleGraph
