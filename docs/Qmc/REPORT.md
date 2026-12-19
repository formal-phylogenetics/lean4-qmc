# Audit of the paper and the formalization

Paper: S. Snir, S. Rao, *Quartets MaxCut: A Divide and Conquer Quartets Algorithm*, IEEE/ACM
Transactions on Computational Biology and Bioinformatics 7(4) (2010) 704-718,
<https://doi.org/10.1109/TCBB.2008.133>. The paper has no arXiv version and no TeX source: the audit
was made against the published PDF, whose algorithm listings are images. Page numbers are the
journal's; the paper numbers its observations and corollaries, and the labels in backticks
(`obs:7`, `claim`, `fig:10:maxcut`) are this formalization's, given in
[`paper_routes.tsv`](paper_routes.tsv) and in the docstrings.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: the quartet graph and Observation 1,
  the edge ratio with Observations 2-6 and Corollaries 1-2, Parametric MaxCut with Observation 7
  and Corollary 3, the algorithm QMC with its termination and the Claim, the examples of Figs. 2,
  4-8 and 10, Observation 8 on MRP, and the measures of Section 3.
- Where a statement is false as printed, the closest correct version is proved together with a
  counterexample to the printed one (Section 4, E-items E4-E6, E10, E12). These corrections were
  agreed with the maintainer.
- The paper's proofs use no cited result (Section 2). The divide and conquer framework that the
  paper introduces, the quartet graph, the four cases of a quartet after a split and the join at the
  artificial taxa, is in the library `PhyloQmc` of the QMC family (lean4-phylo-qmc,
  `PhyloQmc/Amalgamation/`); the parsimony score of Observation 8 is in [`Qmc/Basic/`](../../Qmc/Basic).
- `lake build` succeeds with no `sorry` outside the Challenge, no `axiom` and no `native_decide`;
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library, of the Solution and of the
  required libraries depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge ([`palomar/Qmc/Challenge.lean`](../../palomar/Qmc/Challenge.lean)) restates the main results on copies of the
  definitions in Mathlib's vocabulary, and the Solution proves them from the library; Comparator
  checks the two against each other.
- The proofs follow the paper's arguments, with the departures of Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E5: step 3 of Parametric MaxCut can return a cut with a bad edge as "the perfect cut found". E6: Observation 7 is false for `ε ≥ 1`, when the first MaxCut returns the empty cut. E10: on Fig. 10, Parametric MaxCut returns a split of the tree, not the erroneous cut that the text describes (the caption holds for MaxCut at `0 < α < 4`), and the figure shows three of the tree's six short quartets. |
| Gaps | E6: Observation 7's argument does not cover a run that ends at step 3. E8: the existence of nonsingleton cuts with ratio at least 2 is asserted without proof. E9: the Claim's induction on the number of splits does not go through. |
| Missing hypotheses | E3: Observation 4 needs the taxon to be in a quartet. E4: Observation 5 needs two taxa (a degenerate case, `Q` empty). E6: Observation 7 needs `ε < 1`, or a nonempty first cut. E12: the RF rate is the average of the FP and FN rates only for trees with as many internal edges. |
| Imprecise statements | E1: the deferred case of a quartet after a partition names one part. E2: Corollary 1 has no largest `α < ρ*`. E7: Corollary 3's `O(log \|Q\|)` holds for a fixed `ε`. E11: Observation 8 holds for the characters that code quartets, not for the pendant-edge characters of the MRP matrix. |
| Typos | E13. |
| Redundant hypotheses | Section 5. |
| Use of cited results | None is used in a proof (Section 2). |

## 2. Results from prior work and how the paper uses them

The paper's proofs cite no result. Among its citations, those that bear on its method give context
or the history of the method (the others cite quartet methods and data sets):

- Aho et al. 1981 [1] and Steel 1992 [31]: the rooted triplet algorithm that QMC extends, restated
  in the appendix, and the NP-hardness of quartet compatibility;
- Garey and Johnson [17], Goemans and Williamson [18], Arora, Rao and Vazirani [2]: the
  NP-completeness of MaxCut, and SDP approximations for MaxCut and for graph partitioning ("related
  problems"), which motivate the heuristic;
- Snir and Rao 2006 [29]: the heuristic MaxCut and the constant ratio `α = 3`, used as the lower
  level of QMC with no claim about them;
- Erdős et al. 1999 [14] and [13], [19]: short quartets, the `O(n⁵)` reconstruction from them, and
  quartet methods with confidence;
- Baum [3], Ragan [24]: MRP, whose encoding Section 3 defines.

None of them is formalized. The definitions the paper takes from the literature (split families,
quartet trees and the trees that display them, the restriction of a tree to a set of taxa) are those
of `Phylogenetics`.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A tree has a unique path between two vertices; removing an edge leaves two components | the formal proof of Observation 8 (the paper gives none) | [`Qmc.observation8`](../../Qmc/MRP.lean#L218), from Mathlib's `SimpleGraph.IsTree` and `Phylogenetics.SplitsEquivalence` |
| Binary search halves the interval | Corollary 3 | [`Qmc.corollary3`](../../Qmc/Parametric.lean#L337) |

## 3. Errors and gaps in the paper

### E1. The cases of a quartet after a partition (Section 2.2, p. 706)

The paper defines, for `q = ((a, b), (c, d))` and the partition `P = (X', X̄')`: `q` is satisfied if
"exactly `a` and `b` are in `X'`", violated if "exactly `a` and `c` are in `X'` or exactly `a` and
`d` are in `X'`", and "Otherwise, we have `|{a, b, c, d} ∩ X'| = 3` and we say that `q` is deferred".
The notation `((a, b), (c, d))` leaves free which cherry is written first and in which order (p. 706:
"We write a quartet over `{a, b, c, d}` as `((a, b), (c, d))` if there exists an edge `e_U` such that
`a, b ∈ U` and `c, d ∉ U`"), so the first two cases cover every writing of `q`. The third does not:
when one of its taxa is in `X'`, `|{a, b, c, d} ∩ X'| = 1`, the case that "Otherwise" leaves is the
deferred case for `X̄'`. The formalization states the cases on the quartet tree as a pair of cherries,
symmetric in the two parts: `X'` meets its taxa in a cherry ([`Qmc.Satisfies`](../../Qmc/Graph.lean#L159)), in two taxa that are
not a cherry ([`Qmc.Violates`](../../Qmc/Graph.lean#L163)), or in one or three taxa ([`Qmc.Defers`](../../Qmc/Graph.lean#L167)); [`Qmc.satisfies_quartetTree_iff`](../../Qmc/Graph.lean#L359)
and its siblings show these are the cases of `Phylogenetics.Amalgamation` for every way of writing
the quartet. An imprecision; the results hold.

### E2. Corollary 1 (p. 708)

"`C*` (the cut maximizing `ρ`) is the maximum cut obtained by the maximum `α` s.t. `α < ρ*`." No
largest `α < ρ*` exists. The proof, "since `ρ(C*) > ρ(C')` for every cut `C' ≠ C*`, by Observation
3 we obtain `w(C') < w(C_∅)`", needs `C*` to be the only cut of ratio `ρ*`, and every other cut to
have a bad edge (so that `ρ(C')` is defined); both are implicit in "the cut maximizing `ρ`" and in
`ρ*` being defined. The formalization reads the statement as: when `G(Q)` has no perfect cut and
`C*` is the only cut of largest ratio (with its complement), there is `α₀ < ρ*` such that for every
`α ∈ (α₀, ρ*)` the maximum cut is `C*` ([`Qmc.corollary1`](../../Qmc/Ratio.lean#L190)). The paper's proof, through Observations 2
and 3, proves it.

### E3. Observation 4 (p. 708)

"Let `G = G(Q)`. Then, for any singleton cut `C_s` in `G`, `ρ(C_s) = 2`." If the taxon `v` is in no
quartet of `Q`, the cut `({v}, V ∖ {v})` has no edge, and `ρ` is undefined. The observation holds
when `Q` is "a set of quartets over the taxa set `X`", every taxon being in a quartet
([`Qmc.Covers`](../../Qmc/Ratio.lean#L255)), the hypothesis of [`Qmc.observation4`](../../Qmc/Ratio.lean#L259). In QMC's recursion this can fail at a
subproblem, where a taxon, the artificial one included, may be in none of the quartets passed down;
the termination argument of Section 2.5 uses Observation 4 there, and E8 gives the argument that
does not need it.

### E4. Observation 5 (p. 708)

"`ρ*` is defined and is at most `|E_g| = 4|Q|` iff `G` has no perfect cut." With fewer than two taxa,
`G` has no nonempty cut: it has no perfect cut, and `ρ*` is undefined
([`Qmc.observation5_card_le_one`](../../Qmc/Ratio.lean#L471)). The case is degenerate: a quartet needs four taxa, so `Q` is then
empty. The observation holds on two taxa or more ([`Qmc.observation5`](../../Qmc/Ratio.lean#L450)), which every use of it has:
Parametric MaxCut runs only on nonempty `Q`.

### E5. Step 3 of Parametric MaxCut (p. 709)

The listing's step 3 reads "if `α > |E_g|` return the perfect cut found". The cut found was returned
by MaxCut at `α/2 ≤ |E_g|`, where Observation 6 says nothing, and it need not be perfect. For the
quartet trees `ab|cd, ab|ce, ac|de` on five taxa there is no perfect cut and `ρ* = 10`; every exact
MaxCut returns a nonempty cut at `α = 2, 4, 8` (the cut `{a, b} | {c, d, e}` weighs `10 - α > 0`),
the doubling ends at `α = 16 > 12 = |E_g|`, and step 3 returns the cut found at `α = 8`, which has a
bad edge ([`Qmc.Examples.step3_not_perfect`](../../Qmc/Examples.lean#L493)). Observation 6 itself is correct
([`Qmc.observation6`](../../Qmc/Ratio.lean#L485)). On such runs the returned cut still has ratio `ρ*` (E6).

The listing has no return statement after step 6. The formalization returns the last nonempty cut
found, the cut that Observation 7 describes.

### E6. Observation 7 (p. 709)

"If MaxCut at steps 2b and 6c returns the maximum cut in `G`, the algorithm above returns a cut `C`
with `|ρ(C) - ρ*| < ε`." This is false for `ε ≥ 1`. On the three quartet trees on four taxa every
cut has ratio 2, so `ρ* = 2` and every cut weighs `0` at `α = 2`: an exact MaxCut may return the
empty cut there. Then `b_u = 2`, `b_l = 1`, the bisection never runs for `ε ≥ 1`, and no cut is
returned ([`Qmc.Examples.observation7_false`](../../Qmc/Examples.lean#L438)). This is the only way it fails: when the first MaxCut, at
`α = 2`, returns a nonempty cut, the observation holds for every `ε > 0`
([`Qmc.observation7_of_isNonemptyCut`](../../Qmc/Parametric.lean#L299)), and when it returns the empty cut, which forces `ρ* = 2`, it
holds for `0 < ε < 1`, the first bisection step then finding a nonempty cut ([`Qmc.observation7`](../../Qmc/Parametric.lean#L252)).

The paper's argument, "since we end this search when the interval is of size at most `ε` and there
is a nonempty cut in the interval", covers the runs that reach the bisection. When the doubling ends
above `|E_g|` (step 3, E5), every cut of nonnegative weight at the last `α` has exactly one bad
edge, and so does the cut of ratio `ρ*`; comparing their weights shows that the returned cut has
ratio `ρ*`. The formal proof adds this argument.

### E7. Corollary 3 (p. 709)

"It is invoked `O(log |Q|)` times for every search." The doubling makes at most `log₂(4|Q|)` calls,
and the bisection about `log₂(2|Q|/ε)`: the count is `O(log |Q| + log(1/ε))`, `O(log |Q|)` for a
fixed `ε`. [`Qmc.corollary3`](../../Qmc/Parametric.lean#L337) proves the explicit bound `2 log₂ |Q| + log₂ max(1, 1/ε) + 6`, and
[`Qmc.corollary3_isBigO`](../../Qmc/Parametric.lean#L399) the `O(log |Q|)` with a constant depending on `ε`. The bound holds for every
MaxCut, exact or not.

### E8. Nonsingleton cuts with ratio at least 2 (p. 710)

"As by Observation 4 a singleton cut `C_s` has ratio `ρ(C_s) = 2`, it can be shown that there are
always nonsingleton cuts with ratio at least 2." The paper gives no argument. It holds on four taxa
or more with `Q` nonempty, with "ratio at least 2" meaning `good ≥ 2 bad` together with a good edge
(a perfect cut counting as above 2): [`Qmc.exists_nonsingleton`](../../Qmc/Algorithm.lean#L159). The proof averages over the cuts
with two taxa on one side, over which `good - 2 bad` sums to zero, each quartet tree contributing
`8(n - 2)` good and `4(n - 2)` bad crossings. The sequel (Snir, Rao 2012) gives an argument of this
kind, from the average ratio 2 of a cut.

### E9. The Claim's proof (p. 710)

The Claim: "Suppose the set of quartets is consistent with some tree `T`, and the algorithm QMC
finds at every step, a split consistent with the input set of quartet (for that step). Then, it
returns a tree consistent with the primal input of quartets." The proof inducts on the number of
splits `k` of `T`. Its base case reads "For `k = 1`, the algorithm finds the single split and no
quartet passes to further step", and its step "the algorithm finds a correct split": both take the
split found to be a split of `T`, while the hypothesis gives a split consistent with the quartets.
With `T` the tree with the single split `{1, 2, 5} | {3, 4}`, which satisfies 12|34 and 15|34, the
split `{1, 2} | {3, 4, 5}` is consistent with these quartets and defers 15|34
([`Qmc.Examples.claim_base_case_gap`](../../Qmc/Examples.lean#L394)): the base case fails, and the subproblems' trees need not have
fewer splits than `T`. The Claim holds ([`Qmc.claim`](../../Qmc/Algorithm.lean#L476)), by induction on the recursion with the
paper's steps (Section 7).

### E10. Short quartets and Fig. 10 (Section 2.6, pp. 711-712)

On the tree of Fig. 10a, the caterpillar `12|3|4|56`, with the quartet trees 12|34, 23|45, 34|56 of
Fig. 10b:

- "(b) the three short quartets it induces": under the paper's definition the middle edge
  `{1, 2, 3} | {4, 5, 6}` has four short quartets, 13|45, 13|46, 23|45 and 23|46, since the subtrees
  `{1, 2}` and `{5, 6}` have two taxa closest to their roots ([`Qmc.Examples.fig10_short_middle`](../../Qmc/ShortQuartets.lean#L133)).
  The three of the figure are short ([`Qmc.Examples.fig10_short`](../../Qmc/ShortQuartets.lean#L123)).
- "every edge in the tree satisfies one quartet and defers another": true for the internal edges,
  the middle one deferring two ([`Qmc.Examples.fig10_edges`](../../Qmc/ShortQuartets.lean#L160)); a pendant edge satisfies none.
- "the cut `{{1, 2, 5, 6}, {3, 4}}` gives a gain of `2ε` versus `ε` by any real split": it satisfies
  two of the quartet trees and every split of the tree one, but it also violates 23|45, which the
  comparison leaves out ([`Qmc.Examples.fig10_gain`](../../Qmc/ShortQuartets.lean#L170)).
- The caption, "A MaxCut will put {3,4} in one part and {1,2,5,6} in another as it yields a better
  cut than any cut induced by a tree edge": true for the weights of every `α` with `0 < α < 4`, the
  cut being then the only maximum cut ([`Qmc.Examples.fig10_maxCut`](../../Qmc/ShortQuartets.lean#L181)); from `α = 4` on the splits of
  the tree weigh as much or more ([`Qmc.Examples.fig10_maxCut_four`](../../Qmc/ShortQuartets.lean#L209)).
- "a naive application of the Parametric MaxCut algorithm will return the erroneous splits as
  illustrated in the figures": false for Fig. 10 at a fine precision. The edge ratio is largest,
  `6`, at the splits `{1, 2}` and `{5, 6}` of the tree, and the cut `{3, 4} | {1, 2, 5, 6}` has
  `5`; with an exact MaxCut and `0 < ε < 1`, Parametric MaxCut returns a split of the tree
  ([`Qmc.Examples.fig10_pmc`](../../Qmc/ShortQuartets.lean#L220)). At `ε ≥ 2`, an exact MaxCut that breaks the ties at `α = 4` and `α = 6`
  against the tree makes it return `{3, 4} | {1, 2, 5, 6}` ([`Qmc.Examples.fig10_pmc_coarse`](../../Qmc/ShortQuartets.lean#L256)).

The phenomenon that Section 2.6 describes does occur for the edge ratio, on another tree: with the
cherries `{1, 5}`, `{2, 6}` and `{3, 4}` around a centre and one short quartet for each internal edge,
the only cut of largest ratio, `5`, is `{3, 4, 5} | {1, 2, 6}`, which is not a split, and Parametric
MaxCut returns it for every exact MaxCut and `0 < ε < 1` ([`Qmc.Examples.snow_obstacle`](../../Qmc/ShortQuartets.lean#L348)). The same
happens on Moan and Rusinko's linked system 12|35, 13|45, 14|56 (Section 10), which only the tree of
Fig. 6a displays: its only cut of largest ratio is `{1, 2, 4} | {3, 5, 6}` ([`Qmc.Examples.linked_obstacle`](../../Qmc/ShortQuartets.lean#L420)).
Fig. 10 does not show it, and Fig. 11 does not give its quartets.

### E11. Observation 8 (p. 712)

MRP encodes "every edge `e` in an input subtree `T_i`" as a character, so a quartet input gives,
beside the character of each quartet's internal edge, four characters of its pendant edges, with one
taxon on a side. Their parsimony score is 1 on every tree ([`Qmc.parsimonyScore_pendant`](../../Qmc/MRP.lean#L232)), and "for
every character `C` in `M` … otherwise it is 2" holds for the characters that code quartets
([`Qmc.observation8`](../../Qmc/MRP.lean#L218)). The consequence that the MRP score is the maximum quartet consistency score
holds for them ([`Qmc.mrpScore_eq`](../../Qmc/MRP.lean#L268), [`Qmc.mrpScore_le_iff`](../../Qmc/MRP.lean#L280)); the pendant characters add a constant.
The paper gives no proof of Observation 8.

### E12. The RF rate (Section 3.1, p. 713)

"We note that the RF error rate is the average of these two error rates." The paper does not define
the RF rate. Normalized by the internal edges of both trees, it is the average of the FP and FN
rates when the two trees have as many internal edges ([`Qmc.rfRate_eq_average`](../../Qmc/Evaluation.lean#L60)), as two binary trees
on the same taxa do, and not in general ([`Qmc.rfRate_ne_average`](../../Qmc/Evaluation.lean#L71): on five taxa, a tree with one
internal edge against a binary tree that has it, with FP rate 0, FN rate 1/2 and RF rate 1/3).

### E13. Typos

- p. 705: the lower-level heuristic is "described in Section 2.5"; it is in Section 2.3 and the
  appendix.
- p. 708, the example of Section 2.4: "`w(C'') = -800` versus `w(C'') = -70`": the first is `w(C')`
  ([`Qmc.section24_example`](../../Qmc/Ratio.lean#L114) checks the numbers).
- p. 708, proof of Observation 2: "`w(C') = |E_g ∪ E_c'| - α|E_b ∩ E_C'|`": `∪` for `∩`, and `E_c'`
  for `E_C'`.
- p. 708, proof of Observation 5: the labels `⟹` and `⟸` are exchanged; the part marked `⟹` assumes
  that there is no perfect cut and derives the bound.
- p. 710, step 4 of QMC: "`Q_i ← q = ((a, b), (c, x_i))`", an assignment where a union with `Q_i` is
  meant.
- p. 711, caption of Fig. 8: "`((3, 4, ), (5, 6))`" for `((3, 4), (5, 6))`.
- References: [2] appeared at STOC 2004, not FOCS; [5] is from 2000; [30] is vol. 15, no. 1, not
  "vol. 1, no. 15"; [31] "Subtress" for "Subtrees"; [34] is from 1999; [3]'s title is cut short
  ("... and the desirability of combining gene trees").

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Observation 4 (E3) | the taxon is in a quartet of `Q` (the paper's "quartets over `X`") | a taxon in no quartet: its singleton cut has no edge | [`Qmc.observation4`](../../Qmc/Ratio.lean#L259), hypothesis `Covers Q` |
| Observation 5 (E4) | two taxa or more | one taxon (and no quartet): no nonempty cut, `ρ*` undefined | [`Qmc.observation5`](../../Qmc/Ratio.lean#L450), [`Qmc.observation5_card_le_one`](../../Qmc/Ratio.lean#L471) |
| Observation 7 (E6) | `ε < 1`, or a nonempty cut from the first MaxCut | the three quartet trees on four taxa, `ε = 1`, an empty first cut | [`Qmc.observation7`](../../Qmc/Parametric.lean#L252), [`Qmc.observation7_of_isNonemptyCut`](../../Qmc/Parametric.lean#L299), [`Qmc.Examples.observation7_false`](../../Qmc/Examples.lean#L438) |
| RF rate (E12) | as many internal edges in both trees | five taxa, one internal edge against two | [`Qmc.rfRate_eq_average`](../../Qmc/Evaluation.lean#L60), [`Qmc.rfRate_ne_average`](../../Qmc/Evaluation.lean#L71) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Observation 2 | `α > 0` | kept, as in the paper ([`Qmc.observation2`](../../Qmc/Ratio.lean#L137)); a cut of ratio above `α` weighs more than the empty cut for every `α` |
| Corollary 3 | MaxCut returns the maximum cut | kept; the count holds for every MaxCut |
| The Claim | the quartets are consistent with some tree `T` | kept; the hypothesis on the steps gives a consistent tree at each step, and `T` serves only to give a taxon |

## 6. How the formalization reads the paper

- **Taxa and quartets.** The taxa are a finite type; a quartet tree is the unordered pair of its
  cherries ([`Phylogenetics.QuartetTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L79)); `Q` is a finite set of them, so that repeated quartets are
  one, as in the paper's sets. A tree is the family of the sides of its splits
  ([`Phylogenetics.IsUnrootedTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L52)), and it satisfies a quartet when one of its sides meets the
  quartet's taxa in a cherry ([`Phylogenetics.Displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L96)), the paper's `((a, b), (c, d))`.
- **The graph `G(Q)`.** The good and bad edges between two taxa are counted with multiplicity
  ([`Phylogenetics.Amalgamation.goodEdge`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Graph.lean#L46), `badEdge`, with weight 1 on `Q`); a cut is a set of taxa,
  the same cut as its complement, and contains [`Qmc.good`](../../Qmc/Graph.lean#L68) good and [`Qmc.bad`](../../Qmc/Graph.lean#L71) bad edges.
- **The edge ratio.** `ρ(C)` is undefined for a perfect cut; [`Qmc.edgeRatio`](../../Qmc/Ratio.lean#L32) is `good / bad`, and
  every statement that uses it assumes a bad edge. `ρ*` ([`Qmc.ratioStar`](../../Qmc/Ratio.lean#L51)) is defined when there is a
  nonempty cut and no perfect one.
- **MaxCut.** A procedure on weighted graphs is a parameter; "returns the maximum cut" is
  [`Qmc.IsMaxCut`](../../Qmc/Graph.lean#L514) of what it returns. Ties are its own: the statements hold for every exact MaxCut,
  and the counterexamples exhibit one.
- **Parametric MaxCut.** The listing, as [`Qmc.Model.parametricMaxCut`](../../palomar/Qmc/Challenge.lean#L289) with its loops
  [`Qmc.Model.doubling`](../../palomar/Qmc/Challenge.lean#L237) and [`Qmc.Model.bisection`](../../palomar/Qmc/Challenge.lean#L256); it returns the last nonempty cut found (E5), and
  the number of calls to MaxCut.
- **QMC.** The subproblem on a part `E` has the taxa `Option E`, `none` being the artificial taxon,
  new by construction where the paper names it with the level of the recursion (footnote 1). Step 4
  passes to it the quartet trees with all four taxa in `E`, and those with three, the one outside
  replaced by the artificial taxon ([`Qmc.subQuartets`](../../Qmc/Algorithm.lean#L63)); the listing's
  "`q = ((a, b), (c, d)) ∈ Q : a, b, c ∈ V_i ∧ d ∈ V_{3-i}`" ranges over every writing of `q`, so any
  taxon may be the one outside ([`Qmc.mem_subQuartets`](../../Qmc/Algorithm.lean#L68)). The
  divide step is a parameter ([`Qmc.Divide`](../../Qmc/Algorithm.lean#L48)), Parametric MaxCut for QMC itself ([`Qmc.pmcDivide`](../../Qmc/Algorithm.lean#L55)). The
  recursion carries a budget of steps ([`Qmc.qmcAux`](../../Qmc/Algorithm.lean#L79)) and returns nothing when it runs out: the
  paper's algorithm "might run forever" after a singleton cut ([`Qmc.singletonDivide_forever`](../../Qmc/Algorithm.lean#L305)), and a
  larger budget returns the same tree ([`Qmc.qmcAux_mono`](../../Qmc/Algorithm.lean#L280)). [`Qmc.qmc`](../../Qmc/Algorithm.lean#L94) gives it the number of taxa,
  enough when every cut has two taxa or more on each side ([`Qmc.terminates`](../../Qmc/Algorithm.lean#L248)).
- **The Claim.** "A split consistent with the input set of quartets" reads, with the paper's
  definition of consistency for a set of trees, as an internal edge of some tree satisfying every
  quartet of the step ([`Qmc.SplitConsistent`](../../Qmc/Algorithm.lean#L357)). The paper's definition of a split (p. 706) includes the
  pendant edges; the Claim's proof counts internal edges ("the number of splits `k` in the tree", "a
  tree with two internal nodes"), and a singleton cut, consistent with every consistent set, can make
  the algorithm run forever ([`Qmc.singletonDivide_forever`](../../Qmc/Algorithm.lean#L305)): the reading takes internal edges. "At every step" is [`Qmc.EveryStep`](../../Qmc/Algorithm.lean#L363), on
  the steps of the run. These hypotheses can be met: a divide step that picks a consistent
  split meets them on every consistent input ([`Qmc.everyStep_consistentDivide`](../../Qmc/Algorithm.lean#L593)), and QMC with it
  returns a tree consistent with the quartets ([`Qmc.qmc_consistentDivide`](../../Qmc/Algorithm.lean#L634)). The trees of
  Observation 8 exist too ([`Qmc.isPhylogeneticTree_star`](../../Qmc/MRP.lean#L291)).
- **Short quartets.** On a tree given by its splits, the four subtrees around an edge are the largest
  sides strictly inside each side of the edge ([`Phylogenetics.childClusters`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Hierarchy/Defs.lean#L38)), and the distance from
  the root of a subtree to one of its taxa is the number of sides strictly inside the subtree that
  contain the taxon ([`Qmc.Examples.depthIn`](../../Qmc/ShortQuartets.lean#L48)): the edges on the path between them.
- **Parsimony and MRP.** A tree over `X` is a Mathlib graph that is a tree, with `X` in bijection
  with its leaves ([`Qmc.IsPhylogeneticTree`](../../Qmc/MRP.lean#L41)); the parsimony score of a character is the least
  number of edges with different states at their ends, over the assignments of states that agree
  with it ([`SimpleGraph.parsimonyScore`](../../Qmc/Basic/Combinatorics/SimpleGraph/Parsimony.lean#L43), missing states free).
- **Measures.** FP, FN and RF rates count internal edges ([`Qmc.fpRate`](../../Qmc/Evaluation.lean#L47), [`Qmc.fnRate`](../../Qmc/Evaluation.lean#L51),
  [`Qmc.rfRate`](../../Qmc/Evaluation.lean#L55)). On unrooted trees they are, as real numbers, the
  false negative rate [`Phylogenetics.fnRate`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L143) and the normalized Robinson-Foulds distance
  [`Phylogenetics.nrfDistance`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L148) of lean4-phylogenetics, which count the two sides of each internal
  edge, in `ℚ` ([`Qmc.fnRate_eq_cast_fnRate`](../../Qmc/Evaluation.lean#L147), [`Qmc.fpRate_eq_cast_fnRate`](../../Qmc/Evaluation.lean#L156),
  [`Qmc.rfRate_eq_cast_nrfDistance`](../../Qmc/Evaluation.lean#L165)). The MAST score is over trees on the same taxa, restricted along
  [`Phylogenetics.pullTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splice.lean#L408) ([`Qmc.mastScore`](../../Qmc/Evaluation.lean#L180)).
- **Figures.** The taxa are `Fin n`, the paper's taxon `k` being `k - 1`.

Corrections of statements, agreed with the maintainer: Observation 5 on two taxa or more (E4);
Observation 7 for `ε < 1` (E6); the caption of Fig. 10 for `0 < α < 4`, and the claim on Parametric
MaxCut refuted for `ε < 1` with the coarse case shown (E10); the RF rate for trees with as many
internal edges (E12). Step 3 of Parametric MaxCut is refuted as a claim (E5).

## 7. Departures from the paper's proofs

Every proof follows the paper's argument where the paper gives one, except the following, each
forced by an error or a gap of the paper's argument:

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| The Claim ([`Qmc.claim_divide`](../../Qmc/Algorithm.lean#L463)) | Induction on the number of splits of `T`: the base case finds `T`'s single split and passes no quartet on; the step finds "a correct split" | Induction on the recursion, with the paper's steps: the quartets inside a part and the deferred quartets through the subproblems and the join, the satisfied ones through the split | A split consistent with the quartets need not be a split of `T`, and the subproblems' trees need not have fewer splits ([`Qmc.Examples.claim_base_case_gap`](../../Qmc/Examples.lean#L394)) | E9 |
| Observation 7 ([`Qmc.observation7`](../../Qmc/Parametric.lean#L252)) | The search ends with an interval of width at most `ε` holding a nonempty cut; its upper end comes from Observation 6 when the doubling passes `\|E_g\|` (step 3) | The same for the runs that reach the bisection; for the runs that end at step 3, every cut of nonnegative weight at the last `α` has one bad edge, so the returned cut has ratio `ρ*`; when the first MaxCut returns the empty cut, Corollary 2 places `ρ*` at 2 | The cut of step 3 is found at `α ≤ \|E_g\|`, where Observation 6 says nothing, and can have a bad edge (E5); the interval `[1, 2]` holds no nonempty cut found when the first MaxCut returns the empty cut | E5, E6 |

The results that the paper states without proof (Observations 1, 3 and 8, the existence of
nonsingleton cuts, the termination of QMC, the figures) are proved by arguments of the
formalization's own, which their docstrings describe.

## 8. What each result depends on

No result depends on prior work: the paper's proofs cite none, and [`Qmc/External/`](../../Qmc/External) is empty. The
audit, [`scripts/Audit.lean`](../../scripts/Audit.lean), lists for each result of the paper the results from prior work it uses
(none) and its axioms ([`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice), [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound)). Every proof uses the results
that the paper's proof cites ([`paper_routes.tsv`](paper_routes.tsv)), except the differences
recorded in [`route_differences.tsv`](route_differences.tsv), each with its reason: the departures
of Section 7, results that the paper uses without citing them (Observation 1's counts in
Observation 4, `|E_g| = 4|Q|` in Corollary 3, Observation 3 in Observation 6), and Observation 2,
which the proof of Observation 6 cites for a direction that its conclusion does not need.

## 9. Not formalized

- The experiments of Section 3 (Tables 1-3, Figs. 11-12, the running times) and the real-data
  comparison: empirical findings.
- The heuristic MaxCut of [29] (Section 2.3 and the appendix) and the connected components
  enhancement of Section 2.6.1: algorithms of which the paper claims nothing ("we do not have formal
  proof for the performance of this enhancement"); QMC is formalized with MaxCut as a parameter.
- Fig. 11: a larger example that does not give its quartets.
- The context of Section 2.5 on rooted triplets ("in a recursive rooted setting, every triplet is
  either satisfied, violated, or wholly contained in one of the parts"), about Aho et al.'s
  algorithm.
- The measures of Section 3.2 for supertrees (common edges and MAST score against an input tree),
  definitions of which the paper claims nothing.
- The citations of Section 2, which only give context.
- The paper's open questions: why the accuracies of 90 and 70 percent differ so much under the
  geometric distribution (Section 3.1.2), whether QMC's results on supertrees relate to that
  distribution (Section 4), both experimental; and its further work, how to represent the splits of
  very big input trees by quartets so that QMC gains a clear advantage over MRP (pp. 716-717), a
  question of method. The [catalogue of open questions](https://github.com/vltanh/phylogenetics-open-questions)
  of the collection records them (`qmc.1` to `qmc.4`).

## 10. The paper in the literature

Searched on 2026-12-14: the paper's reference list; OpenAlex's list of the works that cite the paper; Crossref, PubMed, Europe PMC, Semantic Scholar and OpenAlex records (for abstracts, dates and corrections); web search over publisher pages, arXiv, bioRxiv and citation indexes; the hub catalog of quartet amalgamation and optimization; the text of the sequel and of the follow-up papers; and GitHub repository and code search (Lean, Coq, Isabelle, including the mirror of the Archive of Formal Proofs). Kept: the works the paper builds on whose results bear on its rule or its claims, the work on quartet amalgamation and supertrees from 2007 to 2010, and later works that say something about QMC's method, its guarantees, its behaviour on particular inputs, or its relation to the problem it targets. Works that only cite QMC in passing, or only run its software, were left out. Each statement below was read in the work's abstract, theorems or text; an item says so when only part of a work, or none of it, could be read. Timing is by first public version: the paper was received on 1 June 2007, put online on 10 December 2008, and printed in October 2010; a work is before it if it appeared before 1 June 2007, concurrent if between that date and 10 December 2008, and after it otherwise. QMC's method was first described in print in Short Quartet Puzzling (January 2008), which cites the QMC manuscript as submitted.

### Before the paper

- **BUILD.** A. V. Aho, Y. Sagiv, T. G. Szymanski, J. D. Ullman, *Inferring a tree from lowest common ancestors with an application to the optimization of relational expressions*, SIAM J. Comput. 10(3) (1981) 405-421, [doi:10.1137/0210030](https://doi.org/10.1137/0210030). Published. Gives an algorithm that constructs a tree satisfying a set of lowest-common-ancestor constraints, the rooted divide and conquer that QMC carries over to unrooted quartets. Found: QMC's reference list.
- **Complexity of compatibility.** M. Steel, *The complexity of reconstructing trees from qualitative characters and subtrees*, J. Classification 9(1) (1992) 91-116, [doi:10.1007/BF02618470](https://doi.org/10.1007/BF02618470). Published. Shows that deciding whether unrooted trees, even each on four labels, have a common parent tree is NP-complete, while for rooted trees a polynomial algorithm builds the strict consensus of all parent trees. This is the hardness QMC's abstract cites for consistent quartet sets. Found: QMC's reference list.
- **MRP.** B. R. Baum, *Combining trees as a way of combining data sets for phylogenetic inference, and the desirability of combining gene trees*, Taxon 41(1) (1992) 3-10, [doi:10.2307/1222480](https://doi.org/10.2307/1222480); M. A. Ragan, *Matrix representation in reconstructing phylogenetic relationships among the eukaryotes*, BioSystems 28(1-3) (1992) 47-55, [doi:10.1016/0303-2647(92)90007-L](https://doi.org/10.1016/0303-2647(92)90007-L). Published. Baum combines the binary-coded factors of trees from different data sets into one matrix; Ragan's BioSystems paper (the one QMC cites) applies matrix representation to eukaryote data sets. The method usually credited to Ragan in the same year is *Phylogenetic inference based on matrix representation of trees*, Mol. Phylogenet. Evol. 1(1) (1992) 53-58, [doi:10.1016/1055-7903(92)90035-F](https://doi.org/10.1016/1055-7903(92)90035-F), which QMC does not cite. MRP is the method QMC compares against. Found: QMC's reference list; Ragan's BioSystems abstract read on PubMed.
- **Quartet puzzling.** K. Strimmer, A. von Haeseler, *Quartet puzzling: a quartet maximum-likelihood method for reconstructing tree topologies*, Mol. Biol. Evol. 13(7) (1996) 964-969, [doi:10.1093/oxfordjournals.molbev.a025664](https://doi.org/10.1093/oxfordjournals.molbev.a025664). Published. Builds maximum likelihood trees on all quartets, assembles many n-taxon trees from them and returns their majority-rule consensus; reports simulations in which it equals or beats neighbor joining. It is the quartet method QMC's introduction sets out from. Found: QMC's reference list; abstract read through OpenAlex.
- **SDP for weighted quartets.** A. Ben-Dor, B. Chor, D. Graur, R. Ophir, D. Pelleg, *Constructing phylogenies from quartets: elucidation of eutherian superordinal relationships*, J. Comput. Biol. 5(3) (1998) 377-390, [doi:10.1089/cmb.1998.5.377](https://doi.org/10.1089/cmb.1998.5.377) (RECOMB 1998). Published. Embeds the taxa on the unit sphere by semidefinite programming and clusters them; the abstract states that this geometric algorithm runs in polynomial time "but there are no guarantees on the quality of its output", and pairs it with an exact dynamic program of exponential time, run on 15 taxa. QMC replaces the full SDP by a heuristic embedding in three dimensions and recursive cuts. Found: QMC's reference list.
- **Short quartets.** P. L. Erdős, M. A. Steel, L. A. Székely, T. J. Warnow, *A few logs suffice to build (almost) all trees (I)*, Random Structures Algorithms 14(2) (1999) 153-184, [doi:10.1002/(SICI)1098-2418(199903)14:2<153::AID-RSA3>3.0.CO;2-R](https://doi.org/10.1002/(SICI)1098-2418(199903)14:2%3C153::AID-RSA3%3E3.0.CO;2-R), and *Part II*, Theoret. Comput. Sci. 221(1-2) (1999) 77-118, [doi:10.1016/S0304-3975(99)00028-6](https://doi.org/10.1016/S0304-3975(99)00028-6). Published. Part I bounds the sequence length needed to recover almost all trees by a polynomial algorithm (a power of log n under bounded mutation probabilities); Part II gives the faster witness-antiwitness method. The short quartets of these papers are the input QMC's Section 2.6 says a divide and conquer handles badly. Found: QMC's reference list.
- **Approximation scheme for complete inputs.** T. Jiang, P. Kearney, M. Li, *A polynomial time approximation scheme for inferring evolutionary trees from quartet topologies and its application*, SIAM J. Comput. 30(6) (2001) 1942-1961, [doi:10.1137/S0097539799361683](https://doi.org/10.1137/S0097539799361683) (FOCS 1998). Published. A PTAS for maximum quartet consistency when a quartet is given for every four taxa, described in its abstract as the first polynomial algorithm with a performance guarantee for quartet methods. QMC does not cite it; later analyses of QMC's graph start from it. Found: hub catalog.
- **Goemans-Williamson.** M. X. Goemans, D. P. Williamson, *Improved approximation algorithms for maximum cut and satisfiability problems using semidefinite programming*, J. ACM 42(6) (1995) 1115-1145, [doi:10.1145/227683.227684](https://doi.org/10.1145/227683.227684). Published. A randomized 0.87856 approximation for MAX CUT by rounding a semidefinite relaxation. QMC cites it as the model for its "SDP-like" heuristic but does not use it; QMC's graph has negative edge weights, and Snir and Yuster (below) use "its variant that allows for negative weights". Found: QMC's reference list.
- **Rooted-triplet MaxCut.** S. Snir, S. Rao, *Using max cut to enhance rooted trees consistency*, IEEE/ACM TCBB 3(4) (2006) 323-333, [doi:10.1109/TCBB.2006.58](https://doi.org/10.1109/TCBB.2006.58). Published. A divide and conquer for rooted triplets in which "the min cut in the divide step is replaced by a max cut in a variant of the same graph", computed by "a lightweight semidefinite programming-like heuristic"; it guarantees the properties provided by the min-cut methods and is supported experimentally. QMC takes its MaxCut heuristic from this paper and replaces its constant weight ratio (3) by a parametric search. QMC's reference list calls a WABI 2005 paper its preliminary version; the WABI 2005 paper indexed by Crossref with these authors is S. Moran, S. Rao, S. Snir, *Using semi-definite programming to enhance supertree resolvability*, LNCS 3692 (2005) 89-103, [doi:10.1007/11557067_8](https://doi.org/10.1007/11557067_8), not read. Found: QMC's reference list; abstract read on PubMed; WABI record on Crossref.
- **Q-imputation.** B. R. Holland, G. Conner, K. T. Huber, V. Moulton, *Imputing supertrees and supernetworks from quartets*, Syst. Biol. 56(1) (2007) 57-67, [doi:10.1080/10635150601167013](https://doi.org/10.1080/10635150601167013) (WABI 2006, [doi:10.1007/11851561_15](https://doi.org/10.1007/11851561_15)). Published (WABI September 2006). Uses quartet information to add missing taxa to gene trees, then builds consensus networks, and compares the result with MRP. Independent of QMC; Swenson et al. (below) rank Q-imputation with QMC among the methods that beat MRP. Found: web search and Swenson et al.'s comparison.
- **Exact quartet consistency.** G. Wu, J.-H. You, G. Lin, *Quartet-based phylogeny reconstruction with answer set programming*, IEEE/ACM TCBB 4(1) (2007) 139-152, [doi:10.1109/TCBB.2007.1008](https://doi.org/10.1109/TCBB.2007.1008). Published January 2007. Exact search for maximum quartet consistency through an ultrametric representation; it does not cite QMC. Found: web search and the hub catalog.

### Concurrent work

- **Short Quartet Puzzling.** S. Snir, T. Warnow, S. Rao, *Short quartet puzzling: a new quartet-based phylogeny reconstruction algorithm*, J. Comput. Biol. 15(1) (2008) 91-103, [doi:10.1089/cmb.2007.0103](https://doi.org/10.1089/cmb.2007.0103). Published January 2008. Selects quartets biased toward small diameter and amalgamates them with QMC, described there in brief with the good and bad edges and the artificial taxa, with "full details, including mathematical properties", deferred to the QMC manuscript (cited as submitted, 2007); it reports better topological accuracy than neighbor joining and maximum parsimony. It is the first published description of QMC; the QMC sequel calls the implementation used in these studies an "ad hoc extension". Found: QMC's reference list.
- **PhySIC.** V. Ranwez, V. Berry, A. Criscuolo, P.-H. Fabre, S. Guillemot, C. Scornavacca, E. J. P. Douzery, *PhySIC: a veto supertree method with desirable properties*, Syst. Biol. 56(5) (2007) 798-817, [doi:10.1080/10635150701639754](https://doi.org/10.1080/10635150701639754). Published. A polynomial-time veto supertree method whose output provably satisfies a non-contradiction and an induction property, in contrast to QMC's optimization of satisfied quartets without guarantees. Found: Swenson et al.'s comparison; abstract through OpenAlex.
- **Quartet compatibility.** S. Grünewald, P. J. Humphries, C. Semple, *Quartet compatibility and the quartet graph*, Electron. J. Combin. 15 (2008) R103, [doi:10.37236/827](https://doi.org/10.37236/827). Published. Characterizes the compatibility, definitiveness and identification of quartet sets by edge colourings of a "quartet graph" (a different graph from QMC's), and corrects a published minimum number of quartets that identify a tree. Relevant to QMC's Claim, which starts from a compatible set. Found: hub catalog.
- **Noisy quartets.** G. Wu, M.-Y. Kao, G. Lin, J.-H. You, *Reconstructing phylogenies from noisy quartets in polynomial time with a high success probability*, Algorithms Mol. Biol. 3 (2008) 1, [doi:10.1186/1748-7188-3-1](https://doi.org/10.1186/1748-7188-3-1). Published. Under a model of independent quartet errors, polynomial algorithms recover the true tree with stated success probabilities, guarantees that QMC does not claim; it does not cite QMC. Found: web search.

### Since the paper

- **Robinson-Foulds supertrees.** M. S. Bansal, J. G. Burleigh, O. Eulenstein, D. Fernández-Baca, *Robinson-Foulds supertrees*, Algorithms Mol. Biol. 5 (2010) 18, [doi:10.1186/1748-7188-5-18](https://doi.org/10.1186/1748-7188-5-18). Published February 2010. Local search heuristics for the rooted RF supertree problem, compared with MRP; independent of QMC. Found: web search; RFS appears in Swenson et al.'s comparison.
- **Exact models.** A. Morgado, J. Marques-Silva, *Combinatorial optimization solutions for the maximum quartet consistency problem*, Fundam. Inform. 102(3-4) (2010) 363-389, [doi:10.3233/FI-2010-311](https://doi.org/10.3233/FI-2010-311). Published. Exact pseudo-Boolean and SMT models for maximum quartet consistency; it does not cite QMC. Found: hub catalog.
- **Approximation from quartet samples.** S. Snir, R. Yuster, *Reconstructing approximate phylogenetic trees from quartet samples*, SODA 2010, 1035-1044, [doi:10.1137/1.9781611973075.84](https://doi.org/10.1137/1.9781611973075.84); journal version SIAM J. Comput. 41(6) (2012) 1466-1480, [doi:10.1137/11086964X](https://doi.org/10.1137/11086964X). Published. For a uniform random sample of consistent quartets, a polynomial algorithm has expected approximation ratio above 0.425 (0.425 − 0.261η with an η fraction of errors); the SODA version gives 0.468 for a modified algorithm when m = ω̃(n²), the journal version above 0.471 when the tree's split ratio is 1/2. The analysed "Quartets MaxCut" is not the paper's algorithm: it builds QMC's graph with α fixed at 2 ("this choice maximizes our performance guarantee"), takes one cut by Goemans-Williamson, and puts random trees on the two sides. Both versions cite Snir and Rao 2006 for the MaxCut technique and do not cite the QMC paper. Found: OpenAlex citations and web search; SODA text read from the authors' copy.
- **Experimental study.** M. S. Swenson, R. Suri, C. R. Linder, T. Warnow, *An experimental study of Quartets MaxCut and other supertree methods*, WABI 2010, LNCS 6293, 288-299, [doi:10.1007/978-3-642-15294-8_24](https://doi.org/10.1007/978-3-642-15294-8_24); journal version Algorithms Mol. Biol. 6 (2011) 7, [doi:10.1186/1748-7188-6-7](https://doi.org/10.1186/1748-7188-6-7). Published. Describes QMC as "operating in polynomial time and providing no guarantees with respect to its optimization problem"; finds two QMC-based supertree methods usually more accurate than MRP and five other methods, but with "scalability issues", failures to return trees on profiles with large source trees, and an implementation whose failures differ by quartet encoding. It also states that QMC's paper "failed to establish that QMC produced 'better' trees than MRP", since that comparison "showed that QMC had higher average similarity to the source trees under one criterion, and lower average similarity with respect to another"; the study adds that similarity to the source trees is only weakly correlated with accuracy. Found: OpenAlex citations; journal text read.
- **The sequel.** S. Snir, S. Rao, *Quartet MaxCut: a fast algorithm for amalgamating quartet trees*, Mol. Phylogenet. Evol. 62(1) (2012) 1-8, [doi:10.1016/j.ympev.2011.06.021](https://doi.org/10.1016/j.ympev.2011.06.021). Published (online July 2011). A new implementation that handles over a hundred million quartets. It says the implementation behind the 2010 paper "used naive approaches", "led to sub-optimal or even invalid results", and produced "sub-optimal cuts resulting in sub-optimal trees"; the new one starts from the empty cut so that no negative cut is returned, and repeats the MaxCut heuristic until a non-singleton cut is found, arguing that a non-singleton cut of ratio 2 exists because 2 is the average ratio of a cut (the 2010 paper states this existence without proof). Its conclusion attributes to QMC "a theoretical asymptotic guarantee" with "an approximation ratio of around 1/2" for uniformly random quartets, citing Snir and Yuster's SODA paper, whose 0.425 is for the one-cut algorithm above and whose 0.468 needs an added exact 3-cut step. Found: hub catalog; text read.
- **Sparse samples.** S. Snir, R. Yuster, *A linear time approximation scheme for maximum quartet consistency on sparse sampled inputs*, SIAM J. Discrete Math. 25(4) (2011) 1722-1736, [doi:10.1137/110820555](https://doi.org/10.1137/110820555). Published (APPROX-RANDOM 2011 version earlier). A linear-time randomized approximation scheme for samples of Θ(n² log n) consistent quartets. It cites QMC only as evidence that sampled inputs are unavoidable. Found: OpenAlex citations.
- **wQMC.** E. Avni, R. Cohen, S. Snir, *Weighted quartets phylogenetics*, Syst. Biol. 64(2) (2015) 233-242, [doi:10.1093/sysbio/syu087](https://doi.org/10.1093/sysbio/syu087). Published (online November 2014). Weights each edge of QMC's graph by its quartet and seeks the cut maximizing the ratio of total good to total bad weight; reports that wQMC outperforms QMC on noisy inputs, where a QMC tree "may be worse than random". It describes QMC as recursing "until the subset's size is smaller than four" and notes that an input quartet "may be violated by the resulting tree only if one of its 'bad' edges was cut". Found: hub catalog; text read.
- **Statistical consistency of wQMC.** R. Davidson, P. Vachaspati, S. Mirarab, T. Warnow, *Phylogenomic species tree estimation in the presence of incomplete lineage sorting and horizontal gene transfer*, BMC Genomics 16 (Suppl 10) (2015) S1, [doi:10.1186/1471-2164-16-S10-S1](https://doi.org/10.1186/1471-2164-16-S10-S1). Published. Its Theorem 2 makes a summary method statistically consistent if it is "guaranteed to return the unique tree compatible with the dominant quartet trees" whenever they are compatible; it adds that wQMC "may not be statistically consistent" because "it is not guaranteed to solve its optimization problem exactly, even when all the dominant quartet trees are compatible". QMC's Claim gives such a tree only when every cut found is a split of the tree. Found: TREE-QMC report; text read.
- **Small definitive inputs.** E. Moan, J. Rusinko, *Combinatorics of linked systems of quartet trees*, Involve 9(1) (2016) 171-180, [doi:10.2140/involve.2016.9.171](https://doi.org/10.2140/involve.2016.9.171) (arXiv:1405.2464, May 2014). Published. States, without the run's details or the software version, that QMC "does not return a fully resolved tree for the linked system Q1 = {12|35, 13|45, 14|56}" but returns the correct tree for a meshed system containing Q1, and concludes that QMC does "not always find the correct supertree when given a definitive system of quartet trees". On Q1 the only cut of largest edge ratio is `{1, 2, 4} | {3, 5, 6}`, which is not a split of the tree that Q1 defines ([`Qmc.Examples.linked_obstacle`](../../Qmc/ShortQuartets.lean#L420)), so that QMC's first step fails on it, whatever the implementation of an exact MaxCut. Found: OpenAlex citations; text read.
- **Efficient quartet systems.** R. Davidson, M. Lawhorn, J. Rusinko, N. Weber, *Efficient quartet representations of trees and applications to supertree and summary methods*, IEEE/ACM TCBB 15(3) (2018) 1010-1015, [doi:10.1109/TCBB.2016.2638911](https://doi.org/10.1109/TCBB.2016.2638911). Published (accepted December 2016). Defines an efficient quartet system `E(T)`, a definitive subset of a tree's quartets, and reports that QMC returns `T` from `E(T)` for 99.5% of 100-taxon Yule-Harding trees and 79.0% of 1,000-taxon ones, and never from the linked systems `L(T)` of `n − 3` quartets, on which its trees are "largely unresolved". It states that "since QMC is a heuristic algorithm with no theoretical guarantees, it is both impossible to provide a proof that QMC(E(T)) = T for all trees T and unreasonable to expect" it, and asks (Question 1) whether QMC can be modified to return `T` from `E(T)`, or from some definitive set of order `n` quartets. On the six-taxon linked system the first cut fails for every exact MaxCut ([`Qmc.Examples.linked_obstacle`](../../Qmc/ShortQuartets.lean#L420)). Found: hub catalog; text read.
- **QFM line.** R. Reaz, M. S. Bayzid, M. S. Rahman, *Accurate phylogenetic tree reconstruction from quartets: a heuristic approach*, PLoS ONE 9(8) (2014) e104008, [doi:10.1371/journal.pone.0104008](https://doi.org/10.1371/journal.pone.0104008): a Fiduccia-Mattheyses bipartition in place of the MaxCut, compared with QMC (described as "the best quartet amalgamation method to date") and more accurate in most of its simulated conditions. M. Mahbub et al., *wQFM*, Bioinformatics 37(21) (2021) 3734-3743, [doi:10.1093/bioinformatics/btab428](https://doi.org/10.1093/bioinformatics/btab428) (preprint November 2020): weighted QFM, matching or improving on wQMC and ASTRAL. S. A. Mim et al., *Quartet Fiduccia-Mattheyses revisited for larger phylogenetic studies*, Bioinformatics 39(6) (2023) btad332, [doi:10.1093/bioinformatics/btad332](https://doi.org/10.1093/bioinformatics/btad332): a faster QFM with a running-time analysis, compared with QMC and wQMC. A. Rafi et al., *wQFM-TREE*, Bioinform. Adv. 5(1) (2025) vbaf053, [doi:10.1093/bioadv/vbaf053](https://doi.org/10.1093/bioadv/vbaf053) (preprint July 2024): wQFM without listing the quartets. Its introduction lists "Snir and Rao 2010" among summary methods that are "provably statistically consistent"; the QMC paper proves no such property. wQFM-GDL (Rafi et al., RECOMB-CG 2026, LNCS, 139-160, [doi:10.1007/978-3-032-26891-4_8](https://doi.org/10.1007/978-3-032-26891-4_8); preprint [doi:10.1101/2025.04.04.647228](https://doi.org/10.1101/2025.04.04.647228), April 2025) carries the framework to gene duplication and loss. All empirical; none analyses QMC's guarantees. Found: hub catalogs and OpenAlex citations.
- **MaxCut for agreement problems.** V. Chatziafratis, M. Mahdian, S. Ahmadian, *Maximizing agreements for ranking, clustering and hierarchical clustering via MAX-CUT*, AISTATS 2021, PMLR 130, 1657-1665, [arXiv:2102.11548](https://arxiv.org/abs/2102.11548) (February 2021). Published. Extends Snir and Yuster's analysis to desired and forbidden quartets: one MaxCut, then greedy or random trees on each side, satisfies on average at least (0.425 − 0.261ε₁)m₁ + (0.672 − 0.296ε₂)m₂ of them. It cites QMC among "previous experimental works" and analyses only the one-cut algorithm. Found: web search; the bound read in its Theorem 11 (Appendix A.1).
- **Approximation resistance.** V. Chatziafratis, K. Makarychev, *Triplet reconstruction and all other phylogenetic CSPs are approximation resistant*, FOCS 2023, 253-284, [doi:10.1109/FOCS57990.2023.00024](https://doi.org/10.1109/FOCS57990.2023.00024) ([arXiv:2212.12765](https://arxiv.org/abs/2212.12765), December 2022). Published. Assuming the Unique Games Conjecture, it is hard to distinguish triplet instances in which a (1 - ε) fraction is satisfiable from those in which at most 1/3 + ε is (Theorem 1.3), and by reduction unrooted maximum quartet consistency is approximation resistant (Corollary 5.6): no polynomial-time algorithm, a polynomial-time implementation of QMC included, beats a random tree's 1/3 by a constant in the worst case, even on nearly consistent inputs. It cites QMC only for the problem. Found: hub catalog; text read.
- **Linearly many samples.** D. Arvanitakis, V. Chatziafratis, Y. Luo, K. Makarychev, *Optimal phylogenetic reconstruction from sampled quartets*, Proc. 58th STOC (2026) 1777-1788, [doi:10.1145/3798129.3800885](https://doi.org/10.1145/3798129.3800885) ([arXiv:2604.17461](https://arxiv.org/abs/2604.17461), April 2026). Published. Θ(n) random quartets under random classification noise suffice for a tree close to the generating one, by an SDP-based embedding and detection of subtrees, improving the Θ(n² log n) of Snir and Yuster. It cites the QMC sequel (Snir, Rao 2012) and wQMC, not the 2010 paper. Found: web search.
- **TREE-QMC.** Y. Han, E. K. Molloy, *Improving quartet graph construction for scalable and accurate species tree estimation from gene trees*, Genome Res. 33(7) (2023) 1042-1052, [doi:10.1101/gr.277629.122](https://doi.org/10.1101/gr.277629.122) (preprint June 2022). Published. Builds wQMC's graph directly from gene trees and normalizes quartet weights for the artificial taxa; keeps the cut objective with α "optimized using binary search", and states that "TREE-QMC has no such guarantee" of an optimal solution. Found: hub catalog; text read.
- **Weighted TREE-QMC.** Y. Han, E. K. Molloy, *Improved robustness to gene tree incompleteness, estimation errors, and systematic homology errors with weighted TREE-QMC*, Syst. Biol. 74(5) (2025) 758-777, [doi:10.1093/sysbio/syaf009](https://doi.org/10.1093/sysbio/syaf009) (preprint September 2024). Published. Adds support and branch-length weights "within the QMC framework of Snir and Rao"; empirical. Found: hub catalog.
- **TOB-QMC.** J. Dai, Y. Han, E. K. Molloy, *Quartet-based species tree methods enable fast and consistent tree of blobs reconstruction under the network multispecies coalescent*, Genome Res. (2026), [doi:10.1101/gr.282203.126](https://doi.org/10.1101/gr.282203.126) (preprint [doi:10.1101/2025.11.05.686850](https://doi.org/10.1101/2025.11.05.686850), November 2025). Published. Shows that any optimal solution of Weighted Quartet Consensus is a refinement of the tree of blobs almost surely as the number of genes grows, and uses TREE-QMC for that step; its correctness proof for edge contraction assumes the initial tree is a binary refinement, "although this may fail to occur in practice". Found: hub catalog; text read.
- **QRAFT and QUANTA.** A. Rahman, A. Saha, M. S. Bayzid, *QRAFT: scaling coalescent-based species tree inference to one million taxa*, preprint (November 2026), [doi:10.64898/2026.11.05.764586](https://doi.org/10.64898/2026.11.05.764586): a divide and conquer without artificial taxa, statistically consistent through a bipartition test, since "a high quartet score, however, does not guarantee that the selected bipartition is a true species-tree edge"; it cites the 2012 sequel. *QUANTA: a quantum annealing framework for species tree estimation using weighted quartet amalgamation*, preprint (November 2026), [doi:10.64898/2026.11.05.764558](https://doi.org/10.64898/2026.11.05.764558): a QUBO formulation of the bipartition step of the QMC and QFM families whose energy, the abstract states, "correctly orders satisfied, deferred, and violated quartets for any positive penalty weights". Both preprints, not peer reviewed. Found: hub catalog.
- **QMC4.** S. Hakim, S. Snir, *Accurate large-scale phylogenetic reconstruction using sparse random quartet samples*, manuscript (2026), with the repository [shayhakim/Quartet-MaxCut-QMC4-Algorithm](https://github.com/shayhakim/Quartet-MaxCut-QMC4-Algorithm). Unpublished; the manuscript was not found, only the repository's README was read. The README describes a refinement of QMC that evaluates singleton and pair-cut candidates, refines the parameter search, adds randomized cutting planes and local improvement, and compares with a "QMC3", TREE-QMC and wQFM. Found: GitHub search.
- **Survey.** T. Warnow, *Supertree construction: opportunities and challenges*, [arXiv:1805.03530](https://arxiv.org/abs/1805.03530) (May 2018), preprint. Names QMC and quartet puzzling as "the most well-known quartet amalgamation methods" and notes that default quartet-based supertree methods use all quartets, so run in Ω(n⁴) time. Found: OpenAlex citations; text read.
- **Corrections.** No erratum, comment or retraction is linked to the paper in Crossref (no update records) or PubMed (no comment or erratum links), and none turned up in web search; IEEE Xplore was not checked directly. The corrections in the literature are those listed above: the sequel's account of the 2010 implementation, Swenson et al.'s reading of the MRP comparison, and Moan and Rusinko's linked system; Davidson et al.'s remark on consistency is about wQMC.

### Formalizations

- **lean4-tree-qmc** ([formal-phylogenetics/lean4-tree-qmc](https://github.com/formal-phylogenetics/lean4-tree-qmc), commit `36aad54`), a Lean 4 formalization of TREE-QMC, states QMC's framework as TREE-QMC's supplement restates it: the good and bad edges and the cut objective with α, and the edges one quartet tree adds (`TreeQmc/QuartetGraph.lean`); the four cases of a quartet under a bipartition (`supp_quartet_cases`), that satisfied quartets are displayed and violated ones are not by every tree containing the split (`supp_discard`), the base case (`main_recursion_base`), and the conquer step joining two subproblem trees at their artificial taxa into a tree containing the split (`main_conquer`) (`TreeQmc/Framework.lean`). It does not state QMC's Observations on the edge ratio, its bounds for α, the count of MaxCut calls, or its Claim.
- **lean4-tob-qmc** ([formal-phylogenetics/lean4-tob-qmc](https://github.com/formal-phylogenetics/lean4-tob-qmc)) formalizes TREE-QMC's running-time count as TOB-QMC uses it; it does not model QMC.
- **Related, not QMC.** The Lean library of [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (`PaperLib/Combinatorics/UnrootedPhylogeny/`) formalizes linked edge-quartet certificates and the definitiveness theorem of Huber, Moulton and Steel, the setting of Moan and Rusinko's linked systems. [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) has a Lean file on quartet support (a tree inducing the strict plurality quartet on every four taxa is the unique maximizer of total support) and files whose names concern MaxCut approximation (not read).
- No other formalization of QMC, wQMC or the QMC sequel was found: GitHub repository and code search for Lean, Coq and Isabelle (including the mirror of the Archive of Formal Proofs, which returned no entry on phylogenetics), and web search.

## 11. What's next

### Open directions

- **When does the edge ratio find a split?** The paper claims no guarantee, and leaves the question to
  "further theoretical research". With an exact MaxCut, Parametric MaxCut finds a cut of ratio
  within `ε` of `ρ*` (Observation 7), and the Claim rebuilds a consistent tree when every cut found
  is a split of a tree consistent with the quartets; what remains is to know on which consistent
  inputs every cut of largest ratio is such a split. It fails on short quartets
  ([`Qmc.Examples.snow_obstacle`](../../Qmc/ShortQuartets.lean#L348)) and on Moan and Rusinko's linked system of three quartets, which
  defines its tree ([`Qmc.Examples.linked_obstacle`](../../Qmc/ShortQuartets.lean#L420)); a draft answer to the catalogue's question
  `qmc.2` (unrefereed) extends this to other thin compatible inputs. It is open for complete or
  dense quartet sets, and for the efficient quartet systems of Davidson et al. (2018), whose
  Question 1 asks for a modification of QMC that returns the tree from them.
- **Statistical consistency.** Later papers assert (wQFM-TREE, 2025) or doubt (Davidson et al., 2015)
  that QMC is statistically consistent under the multispecies coalescent; the paper proves nothing of
  the kind, and no proof or counterexample is in print.
- **The connected components enhancement** (Section 2.6.1), for which the paper has "no formal
  proof": a guarantee on short quartets, the input it is meant for.

### Simpler proofs

- **The Claim.** Induction on the recursion (Section 7) proves it correctly where the paper's
  induction on the number of splits has a gap (E9); the tree of the hypothesis is then needed only
  to have a taxon.
- **Nonsingleton cuts with ratio at least 2.** The paper gives no argument; averaging `good - 2 bad`
  over the cuts with two taxa on one side gives one in a few lines ([`Qmc.exists_nonsingleton`](../../Qmc/Algorithm.lean#L159); the
  sequel, Snir and Rao 2012, argues from the average ratio of a cut).
- **Corollary 1** has a sharper form: for every `α` between the second largest edge ratio and `ρ*`,
  every maximum cut has ratio `ρ*`; uniqueness of `C*` is then needed only to name the cut.

### The formalization

- QMC's sequel (Snir, Rao 2012) and weighted QMC (Avni, Cohen, Snir 2015) are the next papers of
  the family; their formalizations would build on this repository, and on the framework in
  lean4-phylo-qmc (`PhyloQmc/Amalgamation/`).
- MaxCut is a parameter: the heuristic of the paper's reference [29], and a bound on its quality,
  would complete the algorithm as run.
- [`Qmc/Basic/`](../../Qmc/Basic) holds the parsimony score of a character on a labelled graph, which the library of the
  collection lacks; it moves up when a second paper needs it (Fitch's algorithm and its correctness
  would be the next step).
