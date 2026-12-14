module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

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
  (G.edgeFinset.filter fun e => e.lift ⟨fun u v => f u != f v, fun _ _ => bne_comm⟩).card

/-- The assignment `f` of states to the vertices extends the character `χ` on the labels `φ`: it
gives each labelled vertex with a state that state. -/
def Extends (φ : X → W) (χ : X → Option Bool) (f : W → Bool) : Prop :=
  ∀ x b, χ x = some b → f (φ x) = b

/-- The parsimony score of the character `χ` on the graph `G` labelled by `φ`: the least number of
changes of an assignment of states that extends `χ`. -/
def parsimonyScore (φ : X → W) (χ : X → Option Bool) : ℕ :=
  sInf {n | ∃ f, Extends φ χ f ∧ G.changes f = n}

variable {G}

omit [DecidableEq W] in
/-- The changes of `f` are at most the edges of `S` when every edge of `G` whose ends have different
states is in `S`. -/
theorem changes_le_card {f : W → Bool} {S : Finset (Sym2 W)}
    (h : ∀ a b, G.Adj a b → f a ≠ f b → s(a, b) ∈ S) : G.changes f ≤ S.card := by
  unfold changes
  refine card_le_card fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.lift_mk] at he
    exact h a b he.1 (by simpa using he.2)

omit [DecidableEq W] in
/-- An edge whose ends have different states is a change. -/
theorem one_le_changes {f : W → Bool} {a b : W} (hab : G.Adj a b) (hf : f a ≠ f b) :
    1 ≤ G.changes f := by
  unfold changes
  exact card_pos.2 ⟨s(a, b), mem_filter.2 ⟨mem_edgeFinset.2 hab, by simpa using hf⟩⟩

omit [DecidableEq W] in
/-- With at most one change, two edges whose ends have different states are the same edge. -/
theorem mk_eq_of_changes_le_one {f : W → Bool} (h : G.changes f ≤ 1) {a b c d : W}
    (hab : G.Adj a b) (hf : f a ≠ f b) (hcd : G.Adj c d) (hf' : f c ≠ f d) : s(a, b) = s(c, d) := by
  unfold changes at h
  exact card_le_one.1 h _ (mem_filter.2 ⟨mem_edgeFinset.2 hab, by simpa using hf⟩) _
    (mem_filter.2 ⟨mem_edgeFinset.2 hcd, by simpa using hf'⟩)

omit [DecidableEq W] in
/-- An assignment that extends the character has at least as many changes as the score. -/
theorem parsimonyScore_le {φ : X → W} {χ : X → Option Bool} {f : W → Bool}
    (hf : Extends φ χ f) : G.parsimonyScore φ χ ≤ G.changes f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

omit [DecidableEq W] in
/-- When the labelling is injective, some assignment extends the character with exactly as many
changes as the score. -/
theorem exists_parsimonyScore {φ : X → W} (hφ : Function.Injective φ) (χ : X → Option Bool) :
    ∃ f, Extends φ χ f ∧ G.changes f = G.parsimonyScore φ χ := by
  have hext : Extends φ χ (Function.extend φ (fun x => (χ x).getD false) fun _ => false) := by
    intro x b hx
    rw [hφ.extend_apply, hx, Option.getD_some]
  exact Nat.sInf_mem (s := {n | ∃ f, Extends φ χ f ∧ G.changes f = n}) ⟨_, _, hext, rfl⟩

end SimpleGraph
