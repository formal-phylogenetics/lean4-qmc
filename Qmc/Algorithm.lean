module

public import Qmc.Parametric
public import PhyloQmc.Amalgamation.Conquer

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
`Phylogenetics.Amalgamation.conquer`, the tree of depth 1 `Phylogenetics.starTree`.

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

omit [Fintype V] in
/-- The quartet trees of a subproblem are the two kinds of step 4 of QMC. -/
theorem mem_subQuartets {E : Finset V} {Q : Finset (QuartetTree V)}
    {r : QuartetTree (Option E)} :
    r ∈ subQuartets E Q ↔ ∃ q ∈ Q, (q.taxa ⊆ E ∨ (q.taxa \ E).card = 1) ∧ IsLift E r q := by
  unfold subQuartets
  simp only [mem_filter, mem_univ, true_and]
  refine exists_congr fun q => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero, sdiff_eq_empty_iff_subset]

/-- QMC (`alg:qmc`) with the divide step `divide` and a budget of `n` recursive steps: a tree on the
taxa, given by the sides of its splits, or nothing when the divide step returns no nonempty cut or
the budget runs out. -/
def qmcAux (divide : Divide) : ℕ → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Finset (QuartetTree V) → Option (Finset (Finset V))
  | n, V, _, _, Q =>
    if Q = ∅ then some (Phylogenetics.starTree V)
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

/-- The cuts with two taxa on one side that satisfy a quartet tree are its cherries. -/
theorem filter_satisfies_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (q : QuartetTree V) : (univ.powersetCard 2).filter (fun S => Satisfies S q) = q.val := by
  ext S
  rw [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hS⟩, h⟩
    unfold Satisfies at h
    have hSq : S ∩ q.taxa = S :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hS, q.card_of_mem h])
    rwa [hSq] at h
  · intro h
    refine ⟨⟨subset_univ _, q.card_of_mem h⟩, ?_⟩
    unfold Satisfies
    rwa [inter_eq_left.2 (q.subset_taxa h)]

/-- The cuts with two taxa on one side that violate a quartet tree are the pairs of its taxa other
than its cherries. -/
theorem filter_violates_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (q : QuartetTree V) :
    (univ.powersetCard 2).filter (fun S => Violates S q) = q.taxa.powersetCard 2 \ q.val := by
  ext S
  rw [mem_filter, mem_powersetCard, mem_sdiff, mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hS⟩, h2, hn⟩
    have hSq : S ∩ q.taxa = S := eq_of_subset_of_card_le inter_subset_left (by rw [hS, h2])
    rw [hSq] at hn
    exact ⟨⟨hSq ▸ inter_subset_right, hS⟩, hn⟩
  · rintro ⟨⟨hsub, hS⟩, hn⟩
    refine ⟨⟨subset_univ _, hS⟩, ?_⟩
    unfold Violates
    rw [inter_eq_left.2 hsub]
    exact ⟨hS, hn⟩

/-- Over the cuts with two taxa on one side, a quartet tree has twice as many good edges as bad
ones: its two cherries satisfy it (four good edges each), the four other pairs of its taxa violate it
(two good edges and two bad ones each), the pairs with one of its taxa defer it (two good edges and
one bad one), and the others leave it unaffected. -/
theorem sum_goodIn_powersetCard {V : Type*} [Fintype V] [DecidableEq V] (q : QuartetTree V) :
    ∑ S ∈ univ.powersetCard 2, goodIn q S = 2 * ∑ S ∈ univ.powersetCard 2, badIn q S := by
  simp only [goodIn_eq_ite, badIn_eq_ite, sum_add_distrib, sum_ite, sum_const_zero, add_zero,
    sum_const, smul_eq_mul]
  have hsub : q.val ⊆ q.taxa.powersetCard 2 :=
    fun B hB => mem_powersetCard.2 ⟨q.subset_taxa hB, q.card_of_mem hB⟩
  rw [filter_satisfies_powersetCard, filter_violates_powersetCard, card_sdiff_of_subset hsub,
    card_powersetCard, q.card_taxa, q.property.1, show Nat.choose 4 2 = 6 by decide]
  omega

/-- `s2.5:nonsingleton`: "it can be shown that there are always nonsingleton cuts with ratio at least
2": on four taxa or more, some cut with two taxa on each side or more has at least twice as many good
edges as bad ones, and some good edge (ratio at least 2, or a perfect cut). The paper gives no proof;
the proof here averages over the cuts with two taxa on one side, on which `good - 2 bad` sums to `0`.
If none of them had both properties, each would have `good ≤ 2 bad`, hence `good = 2 bad`, hence no
good edge; but a cherry of a quartet tree of `Q` satisfies it, with four good edges. -/
theorem exists_nonsingleton {V : Type*} [Fintype V] [DecidableEq V] (h4 : 4 ≤ Fintype.card V)
    {Q : Finset (QuartetTree V)}
    (hQ : Q.Nonempty) :
    ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ 2 * bad Q S ≤ good Q S ∧ 0 < good Q S := by
  set P := (univ : Finset V).powersetCard 2
  have hsum : ∑ S ∈ P, good Q S = ∑ S ∈ P, 2 * bad Q S := by
    simp only [good, bad, mul_sum]
    rw [sum_comm, sum_comm (s := P)]
    exact sum_congr rfl fun q _ => by rw [sum_goodIn_powersetCard, mul_sum]
  have hP : ∀ S ∈ P, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card := fun S hS => by
    have := (mem_powersetCard.1 hS).2
    rw [card_compl]
    omega
  by_contra hno
  push Not at hno
  -- If no cut with two taxa on one side had `2 bad ≤ good` and a good edge, every one would have
  -- `good ≤ 2 bad`, hence `good = 2 bad` since the sums agree, hence no good edge.
  have hle : ∀ S ∈ P, good Q S ≤ 2 * bad Q S := fun S hS => by
    by_contra h
    have := hno S (hP S hS).1 (hP S hS).2 (not_le.1 h).le
    omega
  have heq := (sum_eq_sum_iff_of_le hle).1 hsum
  -- A cherry of a quartet tree of `Q` satisfies it, with four good edges.
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨B, C, hqv, hB, -, -, -⟩ := q.exists_eq_pair
  have hBq : B ∈ q.val := by rw [hqv]; exact mem_insert_self _ _
  have hBP : B ∈ P := mem_powersetCard.2 ⟨subset_univ _, hB⟩
  have h0 := hno B (hP B hBP).1 (hP B hBP).2 (heq B hBP).ge
  have hsat : Satisfies B q := by
    unfold Satisfies
    rw [inter_eq_left.2 (q.subset_taxa hBq)]
    exact hBq
  have h4' : goodIn q B = 4 := ((observation1 B q).1 hsat).1
  have : goodIn q B ≤ good Q B := single_le_sum (f := fun q => goodIn q B) (fun _ _ => Nat.zero_le _) hq
  omega

/-- The base case of QMC: on no quartet tree, it returns the star, whatever its budget. -/
theorem qmcAux_of_eq_empty (divide : Divide) (n : ℕ) {Q : Finset (QuartetTree V)} (hQ : Q = ∅) :
    qmcAux divide n Q = some (Phylogenetics.starTree V) := by
  rcases n with _ | m
  · rw [qmcAux.eq_1, ite_eq_left hQ]
  · rcases hd : divide Q with _ | E
    · rw [qmcAux.eq_2 _ _ _ _ _ _ hd, ite_eq_left hQ]
    · rw [qmcAux.eq_3 _ _ _ _ _ _ _ hd, ite_eq_left hQ]

/-- A step of QMC: on nonempty quartet trees, a nonempty cut `E` of the divide step, and trees
returned by the two subproblems, QMC returns their join. -/
theorem qmcAux_succ_eq_some {divide : Divide} {m : ℕ} {Q : Finset (QuartetTree V)} (hQ : Q ≠ ∅)
    {E : Finset V} (hd : divide Q = some E) (hE : IsNonemptyCut E)
    {T₁ : Finset (Finset (Option E))} {T₂ : Finset (Finset (Option (Eᶜ : Finset V)))}
    (h₁ : qmcAux divide m (subQuartets E Q) = some T₁)
    (h₂ : qmcAux divide m (subQuartets Eᶜ Q) = some T₂) :
    qmcAux divide (m + 1) Q = some (conquer E T₁ T₂) := by
  rw [qmcAux.eq_3 _ _ _ _ _ _ _ hd, ite_eq_right hQ, ite_eq_left hE, h₁, h₂]

/-- A tree returned by QMC is the star on no quartet tree, or the join of trees returned by the two
subproblems of a nonempty cut of the divide step, with one step less of budget. -/
theorem qmcAux_eq_some {divide : Divide} {n : ℕ} {Q : Finset (QuartetTree V)}
    {T : Finset (Finset V)} (h : qmcAux divide n Q = some T) :
    (Q = ∅ ∧ T = Phylogenetics.starTree V) ∨
      ∃ m, ∃ E : Finset V, ∃ T₁ : Finset (Finset (Option E)),
      ∃ T₂ : Finset (Finset (Option (Eᶜ : Finset V))), n = m + 1 ∧ Q ≠ ∅ ∧ divide Q = some E ∧
        IsNonemptyCut E ∧ qmcAux divide m (subQuartets E Q) = some T₁ ∧
        qmcAux divide m (subQuartets Eᶜ Q) = some T₂ ∧ T = conquer E T₁ T₂ := by
  by_cases hQ : Q = ∅
  · rw [qmcAux_of_eq_empty divide n hQ, Option.some_inj] at h
    exact Or.inl ⟨hQ, h.symm⟩
  right
  rcases n with _ | m
  · rw [qmcAux.eq_1, ite_eq_right hQ] at h
    exact absurd h (by simp)
  rcases hd : divide Q with _ | E
  · rw [qmcAux.eq_2 _ _ _ _ _ _ hd, ite_eq_right hQ] at h
    exact absurd h (by simp)
  rw [qmcAux.eq_3 _ _ _ _ _ _ _ hd, ite_eq_right hQ] at h
  by_cases hE : IsNonemptyCut E
  · rw [ite_eq_left hE] at h
    rcases h₁ : qmcAux divide m (subQuartets E Q) with _ | T₁ <;>
      rcases h₂ : qmcAux divide m (subQuartets Eᶜ Q) with _ | T₂ <;> rw [h₁, h₂] at h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact ⟨m, E, T₁, T₂, rfl, hQ, rfl, hE, h₁, h₂, (Option.some_inj.1 h).symm⟩
  · rw [ite_eq_right hE] at h
    exact absurd h (by simp)

/-- `s2.5:terminate`: "Assuming we can find these cuts (by the properties of Parametric MaxCut), the
algorithm will terminate": if the divide step returns, for nonempty quartets, a cut with two taxa or
more on each side, QMC returns a tree. -/
theorem terminates (divide : Divide)
    (hdiv : ∀ {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U)), Q.Nonempty →
      ∃ E, divide Q = some E ∧ 2 ≤ E.card ∧ 2 ≤ Eᶜ.card)
    (Q : Finset (QuartetTree V)) : (qmc divide Q).isSome := by
  -- Each subproblem has fewer taxa: a budget of as many steps as taxa suffices.
  suffices H : ∀ n {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U)),
      Fintype.card U ≤ n → (qmcAux divide n Q).isSome from H _ Q le_rfl
  intro n
  induction n with
  | zero =>
    intro U _ _ Q hU
    by_cases hQ : Q = ∅
    · rw [qmcAux_of_eq_empty divide 0 hQ]
      rfl
    · obtain ⟨E, -, hE, hEc⟩ := hdiv Q (ne_empty_iff_nonempty.1 hQ)
      have := card_add_card_compl E
      omega
  | succ m ih =>
    intro U _ _ Q hU
    by_cases hQ : Q = ∅
    · rw [qmcAux_of_eq_empty divide _ hQ]
      rfl
    obtain ⟨E, hd, hE, hEc⟩ := hdiv Q (ne_empty_iff_nonempty.1 hQ)
    have hc := card_add_card_compl E
    obtain ⟨T₁, h₁⟩ := Option.isSome_iff_exists.1
      (ih (subQuartets E Q) (by rw [Fintype.card_option, Fintype.card_coe]; omega))
    obtain ⟨T₂, h₂⟩ := Option.isSome_iff_exists.1
      (ih (subQuartets Eᶜ Q) (by rw [Fintype.card_option, Fintype.card_coe]; omega))
    rw [qmcAux_succ_eq_some hQ hd ⟨card_pos.1 (by omega), card_pos.1 (by omega)⟩ h₁ h₂]
    rfl

/-- QMC returns the same tree with a larger budget: the budget only cuts runs short. -/
theorem qmcAux_mono (divide : Divide) {n m : ℕ} (hnm : n ≤ m) {Q : Finset (QuartetTree V)}
    {T : Finset (Finset V)} (h : qmcAux divide n Q = some T) : qmcAux divide m Q = some T := by
  induction n generalizing m V with
  | zero =>
    rcases qmcAux_eq_some h with ⟨hQ, rfl⟩ | ⟨k, -, -, -, hk, -⟩
    · exact qmcAux_of_eq_empty divide m hQ
    · omega
  | succ n ih =>
    rcases qmcAux_eq_some h with ⟨hQ, rfl⟩ | ⟨k, E, T₁, T₂, hk, hQ, hd, hE, h₁, h₂, rfl⟩
    · exact qmcAux_of_eq_empty divide m hQ
    · obtain rfl : n = k := by omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact qmcAux_succ_eq_some hQ hd hE (ih (by omega) h₁) (ih (by omega) h₂)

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
  induction n generalizing V with
  | zero => rw [qmcAux.eq_1, ite_eq_right hQ.ne_empty]
  | succ m ih =>
    rw [Option.eq_none_iff_forall_ne_some]
    intro T h
    rcases qmcAux_eq_some h with ⟨hQ', -⟩ | ⟨k, E, T₁, T₂, hk, -, hd, -, -, h₂, -⟩
    · exact hQ.ne_empty hQ'
    obtain rfl : m = k := by omega
    -- The divide step returns a singleton, so every quartet tree has at most one taxon outside its
    -- complement, and passes to the subproblem on the complement.
    have hE : E.card = 1 := by
      simp only [singletonDivide, dite_eq_left hQ, Option.some_inj] at hd
      rw [← hd, card_singleton]
    obtain ⟨q, hq⟩ := hQ
    have hq₁ : (q.taxa \ Eᶜ).card ≤ 1 := by
      rw [← hE]
      exact card_le_card fun x hx => by simpa using (mem_sdiff.1 hx).2
    obtain ⟨r, hr⟩ := exists_isLift q hq₁
    have hne : (subQuartets Eᶜ Q).Nonempty := ⟨r, mem_filter.2 ⟨mem_univ _, q, hq, hq₁, hr⟩⟩
    rw [ih hne] at h₂
    exact absurd h₂ (by simp)

/-- The trees returned by QMC are unrooted trees on the taxa, when there are taxa. -/
theorem isUnrootedTree_of_qmc [Nonempty V] (divide : Divide) {Q : Finset (QuartetTree V)}
    {T : Finset (Finset V)} (h : qmc divide Q = some T) : IsUnrootedTree T := by
  -- The result is the star, or the join of the results of the subproblems, whose taxa include the
  -- artificial one.
  suffices H : ∀ n {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
      {Q : Finset (QuartetTree U)} {T : Finset (Finset U)},
      qmcAux divide n Q = some T → IsUnrootedTree T from H _ h
  intro n
  induction n with
  | zero =>
    intro U _ _ _ Q T h
    rcases qmcAux_eq_some h with ⟨-, rfl⟩ | ⟨k, -, -, -, hk, -⟩
    · exact Phylogenetics.isUnrootedTree_starTree
    · omega
  | succ m ih =>
    intro U _ _ _ Q T h
    rcases qmcAux_eq_some h with ⟨-, rfl⟩ | ⟨k, E, T₁, T₂, hk, -, -, hE, h₁, h₂, rfl⟩
    · exact Phylogenetics.isUnrootedTree_starTree
    · obtain rfl : m = k := by omega
      exact (conquer_spec hE.1 hE.2 (ih h₁) (ih h₂)).1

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

/-- A side `E` of a tree, with two taxa of a quartet tree that the tree displays, meets it in a
cherry: the split `E | Eᶜ` does not violate it, since the side displaying it is compatible with `E`
(the argument of `Phylogenetics.Amalgamation.discard`). -/
theorem inter_taxa_mem_of_displays {U : Type} [Fintype U] [DecidableEq U]
    {T : Finset (Finset U)} (hT : IsUnrootedTree T) {E : Finset U} (hE : E ∈ T)
    {q : QuartetTree U} (hd : Displays T q) (h2 : (E ∩ q.taxa).card = 2) :
    E ∩ q.taxa ∈ q.val := by
  obtain ⟨X, hX, hXq⟩ := hd
  have hB2 := q.card_of_mem hXq
  have hC := q.sdiff_mem hXq
  have hC2 := q.card_of_mem hC
  rcases hT.compatible hX hE with h | h | h | h
  · have heq : X ∩ q.taxa = E ∩ q.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter h subset_rfl) (by rw [h2, hB2])
    rwa [← heq]
  · have heq : E ∩ q.taxa = X ∩ q.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter h subset_rfl) (by rw [h2, hB2])
    rwa [heq]
  · have hsub : E ∩ q.taxa ⊆ q.taxa \ (X ∩ q.taxa) := fun x hx =>
      mem_sdiff.2 ⟨(mem_inter.1 hx).2, fun hx' =>
        disjoint_left.1 h (mem_inter.1 hx').1 (mem_inter.1 hx).1⟩
    have heq : E ∩ q.taxa = q.taxa \ (X ∩ q.taxa) :=
      eq_of_subset_of_card_le hsub (by rw [h2, hC2])
    rwa [heq]
  · have hsub : q.taxa \ (E ∩ q.taxa) ⊆ X ∩ q.taxa := fun x hx => by
      obtain ⟨hxq, hxE⟩ := mem_sdiff.1 hx
      rcases mem_union.1 (h ▸ mem_univ x : x ∈ X ∪ E) with h' | h'
      · exact mem_inter.2 ⟨h', hxq⟩
      · exact absurd (mem_inter.2 ⟨h', hxq⟩) hxE
    have hcard : (q.taxa \ (E ∩ q.taxa)).card = 2 := by
      rw [card_sdiff_of_subset inter_subset_right, q.card_taxa, h2]
    have heq : q.taxa \ (E ∩ q.taxa) = X ∩ q.taxa :=
      eq_of_subset_of_card_le hsub (by rw [hcard, hB2])
    rwa [← heq, Finset.sdiff_sdiff_eq_self inter_subset_right] at hC

/-- The induction of the Claim, on the steps of the run: with a budget of at least as many steps as
taxa, QMC returns an unrooted tree that displays every quartet tree, when the divide step returns at
every step a split consistent with the quartet trees of that step. -/
theorem exists_qmcAux_of_everyStep (divide : Divide) {U : Type} [Fintype U] [DecidableEq U]
    {Q : Finset (QuartetTree U)} (hsteps : EveryStep divide SplitConsistent U Q) :
    ∀ n, Nonempty U → Fintype.card U ≤ n →
      ∃ T, qmcAux divide n Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q := by
  induction hsteps with
  | empty hQ =>
    intro n _ _
    exact ⟨_, qmcAux_of_eq_empty divide n hQ, Phylogenetics.isUnrootedTree_starTree,
      fun q hq => by simp [hQ] at hq⟩
  | @step U _ _ Q E hd hP _ _ ih₁ ih₂ =>
    intro n hne hn
    by_cases hQ : Q = ∅
    · exact ⟨_, qmcAux_of_eq_empty divide n hQ, Phylogenetics.isUnrootedTree_starTree,
        fun q hq => by simp [hQ] at hq⟩
    -- The split `E` has two taxa or more on each side: each subproblem has fewer taxa.
    obtain ⟨hE2, hEc2, T', hT', hET', hdT'⟩ := hP
    have hc := card_add_card_compl E
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hE : IsNonemptyCut E := ⟨card_pos.1 (by omega), card_pos.1 (by omega)⟩
    obtain ⟨T₁, h₁, hT₁, hd₁⟩ :=
      ih₁ m ⟨none⟩ (by rw [Fintype.card_option, Fintype.card_coe]; omega)
    obtain ⟨T₂, h₂, hT₂, hd₂⟩ :=
      ih₂ m ⟨none⟩ (by rw [Fintype.card_option, Fintype.card_coe]; omega)
    obtain ⟨hU, hEmem, -⟩ := conquer_spec hE.1 hE.2 hT₁ hT₂
    refine ⟨_, qmcAux_succ_eq_some hQ hd hE h₁ h₂, hU, fun q hq => ?_⟩
    -- A quartet tree inside `E` or deferred with three taxa in `E`: through the subproblem on `E`.
    by_cases hq₁ : (q.taxa \ E).card ≤ 1
    · obtain ⟨r, hr⟩ := exists_isLift q hq₁
      exact displays_conquer_left T₂ hq₁ hr (hd₁ r (mem_filter.2 ⟨mem_univ _, q, hq, hq₁, hr⟩))
    -- Symmetrically, through the subproblem on `Eᶜ`.
    by_cases hq₂ : (q.taxa \ Eᶜ).card ≤ 1
    · obtain ⟨r, hr⟩ := exists_isLift q hq₂
      exact displays_conquer_right T₁ hq₂ hr (hd₂ r (mem_filter.2 ⟨mem_univ _, q, hq, hq₂, hr⟩))
    -- Two taxa on each side: the split satisfies it, and is a side of the join.
    have h2 : (E ∩ q.taxa).card = 2 := by
      have h' : q.taxa \ Eᶜ = E ∩ q.taxa := by
        ext x
        simp [and_comm]
      have := card_sdiff_add_card_inter q.taxa E
      rw [q.card_taxa, inter_comm] at this
      rw [h'] at hq₂
      omega
    exact ⟨E, hEmem, inter_taxa_mem_of_displays hT' hET' (hdT' q hq) h2⟩

/-- The **Claim** (`claim`), for any divide step. Suppose the set of quartets is consistent with some
tree `T`, and the algorithm QMC finds at every step a split consistent with the input set of quartets
(for that step). Then it returns a tree consistent with the primal input of quartets.

Departure from the paper: the paper inducts on the number of splits of `T`, which needs the split
found at each step to be a split of `T` (`Qmc.Examples.claim_base_case_gap`); the proof inducts on the
recursion, with the paper's steps: the quartets inside a part and the deferred quartets through the
subproblems and the join, the satisfied ones through the split. The tree `T` of the hypothesis serves
only to give a taxon; at each step, the tree that witnesses the consistent split takes its role. -/
theorem claim_divide (divide : Divide) {Q : Finset (QuartetTree V)}
    (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q)
    (hsteps : EveryStep divide SplitConsistent V Q) :
    ∃ T, qmc divide Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q := by
  -- A tree has a hierarchy, whose root is nonempty: there are taxa.
  obtain ⟨-, ⟨H, hH, -⟩, -⟩ := hcons
  obtain ⟨x, -⟩ := hH.2.2.1 univ hH.1
  exact exists_qmcAux_of_everyStep divide hsteps _ ⟨x⟩ le_rfl

/-- The **Claim** (`claim`). Suppose the set of quartets is consistent with some tree `T`, and the
algorithm QMC finds at every step a split consistent with the input set of quartets (for that step).
Then it returns a tree consistent with the primal input of quartets. This is `claim_divide` with
Parametric MaxCut as the divide step; `claim_divide` states how its proof departs from the paper's. -/
theorem claim (maxCut : MaxCutProc) (ε : ℝ) {Q : Finset (QuartetTree V)}
    (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q)
    (hsteps : EveryStep (pmcDivide maxCut ε) SplitConsistent V Q) :
    ∃ T, qmcPMC maxCut ε Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q :=
  claim_divide (pmcDivide maxCut ε) hcons hsteps

/-! ### The hypotheses of the Claim can be met -/

open scoped Classical in
/-- A divide step that returns a split consistent with the quartet trees (`SplitConsistent`) when
there is one. -/
def consistentDivide : Divide := fun {_} _ _ Q =>
  if h : ∃ E, SplitConsistent Q E then some h.choose else none

/-- A tree that displays every quartet tree of a nonempty `Q` has a split consistent with `Q`: a side
that traces a cherry of one of them has two of its taxa, and its complement the other two. -/
theorem exists_splitConsistent {Q : Finset (QuartetTree V)} {T : Finset (Finset V)}
    (hT : IsUnrootedTree T) (hTQ : ∀ q ∈ Q, Displays T q) (hQ : Q.Nonempty) :
    ∃ E, SplitConsistent Q E := by
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨A, hA, hAq⟩ := hTQ q hq
  have h1 := q.card_of_mem hAq
  have h2 := q.card_of_mem (q.sdiff_mem hAq)
  have hsub : q.taxa \ (A ∩ q.taxa) ⊆ Aᶜ := fun x hx => by
    rw [mem_sdiff, mem_inter] at hx
    exact mem_compl.2 fun h => hx.2 ⟨h, hx.1⟩
  have hA2 := card_le_card (inter_subset_left (s₁ := A) (s₂ := q.taxa))
  have hAc2 := card_le_card hsub
  exact ⟨A, by omega, by omega, T, hT, hA, hTQ⟩

/-- Two compatible sides `A` and `E`, with two taxa of a quartet tree in `A` and at most one outside
`E`, are nested: `A` lies inside `E`, or `A` and `E` cover the species. -/
theorem subset_or_union_eq_univ_of_compatible {A E : Finset V}
    (hAE : A ⊆ E ∨ E ⊆ A ∨ Disjoint A E ∨ A ∪ E = univ) {q : QuartetTree V}
    (hAq : (A ∩ q.taxa).card = 2) (hq : (q.taxa \ E).card ≤ 1) : A ⊆ E ∨ A ∪ E = univ := by
  have hc := card_sdiff_add_card_inter q.taxa E
  rw [q.card_taxa] at hc
  rcases hAE with h | h | h | h
  · exact Or.inl h
  · have := card_le_card (show q.taxa ∩ E ⊆ A ∩ q.taxa from fun x hx =>
      mem_inter.2 ⟨h (mem_inter.1 hx).2, (mem_inter.1 hx).1⟩)
    omega
  · have := card_le_card (show A ∩ q.taxa ⊆ q.taxa \ E from fun x hx =>
      mem_sdiff.2 ⟨(mem_inter.1 hx).2, disjoint_left.1 h (mem_inter.1 hx).1⟩)
    omega
  · exact Or.inr h

/-- The species that a taxon of the subproblem on `E` stands for, with the species `e₀` for its
artificial taxon. -/
def ofSide (E : Finset V) (e₀ : V) : Option E → V := fun z => z.elim e₀ Subtype.val

omit [Fintype V] [DecidableEq V] in
/-- With a species `e₀` outside `E` for the artificial taxon, the taxa of the subproblem on `E`
stand for distinct species. -/
theorem ofSide_injective {E : Finset V} {e₀ : V} (he₀ : e₀ ∉ E) :
    Function.Injective (ofSide E e₀) := by
  rintro (_ | ⟨x, hx⟩) (_ | ⟨y, hy⟩) h
  · rfl
  · change e₀ = y at h
    exact absurd (h ▸ hy) he₀
  · change x = e₀ at h
    exact absurd (h ▸ hx) he₀
  · change x = y at h
    subst h
    rfl

/-- A side `A` inside `E`, or covering the species with `E`, holds a species exactly when it holds
the species that the subproblem on `E` reads it as: itself inside `E`, and `e₀`, outside `E`,
otherwise. -/
theorem ofSide_toSide_mem_iff {E A : Finset V} {e₀ : V} (he₀ : e₀ ∉ E)
    (hA : A ⊆ E ∨ A ∪ E = univ) (x : V) : ofSide E e₀ (toSide E x) ∈ A ↔ x ∈ A := by
  by_cases hx : x ∈ E
  · rw [toSide_of_mem hx]
    rfl
  · rw [toSide_of_not_mem hx]
    change e₀ ∈ A ↔ x ∈ A
    rcases hA with h | h
    · exact iff_of_false (fun h' => he₀ (h h')) (fun h' => hx (h h'))
    · exact iff_of_true ((mem_union.1 (h ▸ mem_univ e₀)).resolve_right he₀)
        ((mem_union.1 (h ▸ mem_univ x)).resolve_right hx)

/-- A tree with the side `E` that displays a quartet tree with at most one taxon outside `E` displays
its reading in the subproblem on `E`, once restricted to the taxa of the subproblem with a species
`e₀` outside `E` for the artificial taxon: the side that displays the quartet tree is nested with
`E`, so that it holds `e₀` exactly when it holds the taxon outside `E`. -/
theorem displays_pullTree_ofSide {T : Finset (Finset V)} (hT : IsUnrootedTree T) {E : Finset V}
    (hE : E ∈ T) {e₀ : V} (he₀ : e₀ ∉ E) {q : QuartetTree V} (hq : (q.taxa \ E).card ≤ 1)
    (hd : Displays T q) {r : QuartetTree (Option E)} (hr : IsLift E r q) :
    Displays (pullTree (ofSide E e₀) T) r := by
  rw [displays_pullTree_iff (ofSide_injective he₀)]
  obtain ⟨A, hA, hAq⟩ := hd
  have key := ofSide_toSide_mem_iff he₀
    (subset_or_union_eq_univ_of_compatible (hT.compatible hA hE) (q.card_of_mem hAq) hq)
  have hr' : r.val = q.val.image (image (toSide E)) := hr
  refine ⟨A, hA, ?_⟩
  rw [QuartetTree.map_taxa, QuartetTree.map_val, hr.taxa, hr', image_image, image_image]
  refine mem_image.2 ⟨A ∩ q.taxa, hAq, ?_⟩
  ext y
  simp only [Function.comp, image_image, mem_image, mem_inter]
  constructor
  · rintro ⟨x, ⟨hxA, hxq⟩, rfl⟩
    exact ⟨(key x).2 hxA, x, hxq, rfl⟩
  · rintro ⟨hyA, x, hxq, rfl⟩
    exact ⟨x, ⟨(key x).1 hyA, hxq⟩, rfl⟩

/-- A tree with the side `E` that displays the quartet trees `Q` displays those of the subproblem on
`E`, once restricted to its taxa with a species `e₀` outside `E` for the artificial taxon. -/
theorem displays_subQuartets {T : Finset (Finset V)} (hT : IsUnrootedTree T) {E : Finset V}
    (hE : E ∈ T) {e₀ : V} (he₀ : e₀ ∉ E) {Q : Finset (QuartetTree V)}
    (hTQ : ∀ q ∈ Q, Displays T q) :
    ∀ r ∈ subQuartets E Q, Displays (pullTree (ofSide E e₀) T) r := by
  intro r hr
  obtain ⟨q, hq, hq₁, hrq⟩ := (mem_filter.1 hr).2
  exact displays_pullTree_ofSide hT hE he₀ hq₁ (hTQ q hq) hrq

/-- The hypotheses of the Claim can be met: on quartet trees that an unrooted tree satisfies, the
divide step that picks a consistent split finds one at every step. -/
theorem everyStep_consistentDivide {Q : Finset (QuartetTree V)}
    (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q) :
    EveryStep consistentDivide SplitConsistent V Q := by
  -- Each subproblem has fewer taxa, and the restriction of a tree with the split displays its
  -- quartet trees.
  suffices H : ∀ n {U : Type} [Fintype U] [DecidableEq U] (Q : Finset (QuartetTree U)),
      Fintype.card U ≤ n → (∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q) →
        EveryStep consistentDivide SplitConsistent U Q from H _ Q le_rfl hcons
  intro n
  induction n with
  | zero =>
    intro U _ _ Q hU hcons
    by_cases hQ : Q = ∅
    · exact .empty hQ
    · obtain ⟨q, -⟩ := ne_empty_iff_nonempty.1 hQ
      have := card_le_univ q.taxa
      rw [q.card_taxa] at this
      omega
  | succ m ih =>
    intro U _ _ Q hU ⟨T, hT, hTQ⟩
    by_cases hQ : Q = ∅
    · exact .empty hQ
    have hex := exists_splitConsistent hT hTQ (ne_empty_iff_nonempty.1 hQ)
    have hd : consistentDivide Q = some hex.choose := dite_eq_left hex
    obtain ⟨hE2, hEc2, T', hT', hET', hdT'⟩ := hex.choose_spec
    set E := hex.choose
    have hc := card_add_card_compl E
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < E.card by omega)
    obtain ⟨y, hy⟩ := card_pos.1 (show 0 < Eᶜ.card by omega)
    have hx' : x ∉ Eᶜ := by simpa using hx
    have hy' : y ∉ E := mem_compl.1 hy
    refine .step hd hex.choose_spec (ih _ ?_ ⟨pullTree (ofSide E y) T',
      pullTree_isUnrootedTree (ofSide_injective hy') hT' ?_,
      displays_subQuartets hT' hET' hy' hdT'⟩) (ih _ ?_ ⟨pullTree (ofSide Eᶜ x) T',
      pullTree_isUnrootedTree (ofSide_injective hx') hT' ?_,
      displays_subQuartets hT' (hT'.compl_mem hET') hx' hdT'⟩) <;>
    · rw [Fintype.card_option, Fintype.card_coe]
      omega

/-- QMC with a divide step that picks consistent splits returns a tree consistent with every
consistent set of quartet trees (the Claim, with its hypotheses met). -/
theorem qmc_consistentDivide {Q : Finset (QuartetTree V)}
    (hcons : ∃ T, IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q) :
    ∃ T, qmc consistentDivide Q = some T ∧ IsUnrootedTree T ∧ ∀ q ∈ Q, Displays T q :=
  claim_divide consistentDivide hcons (everyStep_consistentDivide hcons)

end Qmc
