# QMC (Snir, Rao 2010), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-qmc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-qmc/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Sagi Snir and Satish Rao (2010), "Quartets MaxCut: A
Divide and Conquer Quartets Algorithm", IEEE/ACM Transactions on Computational Biology and
Bioinformatics 7(4), 704-718, [doi:10.1109/TCBB.2008.133](https://doi.org/10.1109/TCBB.2008.133).
QMC builds a tree from quartet trees by divide and conquer. At each step it forms a graph on the
taxa, with four "good" edges across and two "bad" edges along the cherries of each quartet tree, and
seeks the cut of largest ratio of good to bad edges, by a binary search on a weight `α` over a
heuristic MaxCut. It then solves each part with an artificial taxon standing for the other, and joins
the two trees at the artificial taxa. The paper proves the observations behind the search and a claim
that splits consistent with the quartets rebuild a tree consistent with them.

Every mathematical claim of the paper is formalized and proved: the observations on the quartet
graph and the edge ratio (Observations 1-6, Corollaries 1-2), Parametric MaxCut (Observation 7,
Corollary 3), the algorithm QMC with its termination and the Claim, the examples of Figs. 2, 4-8 and
10, Observation 8 on MRP, and the measures of Section 3. The formalization is unconditional. Several
statements are false as printed: Observation 7 for `ε ≥ 1`, step 3 of Parametric MaxCut, and the
claims of Section 2.6 on Fig. 10. Each is formalized in its closest correct form, with a
counterexample to the printed one. The paper belongs to the hub
[lean4-phylo-combinatorics](https://github.com/formal-phylogenetics/lean4-phylo-combinatorics), in
the collection rooted at [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| The quartet graph `G(Q)` and the cases of a quartet after a partition (Section 2.2, Observation 1) | Proved, the cases stated symmetrically in the two parts (E1) |
| The edge ratio (Section 2.4: Observations 2-6, Corollaries 1-2, the example) | Proved; Observation 4 when every taxon is in a quartet (E3), Observation 5 on two taxa or more (E4), Corollary 1 read for every `α` close to `ρ*` (E2) |
| Parametric MaxCut (Observation 7, Corollary 3) | Proved, Observation 7 for `0 < ε < 1`, and for every `ε > 0` when the first MaxCut returns a nonempty cut (E6); refuted for `ε ≥ 1`, and step 3 refuted (E5) |
| QMC (Section 2.5): nonsingleton cuts, termination, the Claim, Figs. 6-8 | Proved; nonsingleton cuts of ratio at least 2 when `Q` is nonempty (E8) |
| Short quartets (Section 2.6, Fig. 10) | Proved in corrected form: the caption for `0 < α < 4`; the claim on Parametric MaxCut refuted for Fig. 10 and shown on other inputs (E10) |
| Observation 8 and MRP (Section 3) | Proved for the characters that code quartets (E11) |
| The measures of Section 3.1 | Proved; the RF rate as an average for trees with as many internal edges (E12) |
| Experiments, the heuristic MaxCut, the connected components enhancement | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/Qmc/Challenge.lean`](palomar/Qmc/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Observation 1 ✓ | [`Qmc.observation1`](Qmc/Graph.lean#L411) | A satisfied quartet tree puts four good edges in the cut, a deferred one two good edges and one bad, a violated one two good and two bad. |
| Observations 2, 3 ✓ | [`Qmc.observation2`](Qmc/Ratio.lean#L137), [`Qmc.observation3`](Qmc/Ratio.lean#L148) | A cut of ratio above `α` makes every maximum cut weigh more than the empty cut; a cut of ratio below `α` weighs less than it. |
| Corollary 1 ✓ | [`Qmc.corollary1`](Qmc/Ratio.lean#L190) | Without a perfect cut, the only cut `C*` of largest ratio is the maximum cut for every `α` below `ρ*` close enough to it. |
| Observation 4, Corollary 2 ✓ | [`Qmc.observation4`](Qmc/Ratio.lean#L259), [`Qmc.corollary2`](Qmc/Ratio.lean#L349) | When every taxon is in a quartet, singleton cuts have ratio `2`; `ρ* ≥ 2` whenever it is defined. |
| Observations 5, 6 ✓ | [`Qmc.observation5`](Qmc/Ratio.lean#L450), [`Qmc.observation6`](Qmc/Ratio.lean#L485) | `G(Q)` has `4\|Q\|` good edges; `ρ*` is defined and at most `4\|Q\|` iff there is no perfect cut; for `α > 4\|Q\|` a nonempty maximum cut is perfect. |
| Observation 7 ✓ | [`Qmc.observation7`](Qmc/Parametric.lean#L252), [`Qmc.observation7_of_isNonemptyCut`](Qmc/Parametric.lean#L299) | With an exact MaxCut and `0 < ε < 1`, Parametric MaxCut returns a cut with `\|ρ(C) − ρ*\| < ε`; for every `ε > 0` when the first MaxCut returns a nonempty cut. |
| Corollary 3 ✓ | [`Qmc.corollary3`](Qmc/Parametric.lean#L337) | Parametric MaxCut calls MaxCut at most `2 log₂\|Q\| + log₂ max(1, 1/ε) + 6` times. |
| Section 2.5 ✓ | [`Qmc.exists_nonsingleton`](Qmc/Algorithm.lean#L159), [`Qmc.terminates`](Qmc/Algorithm.lean#L248) | On four taxa or more and a nonempty `Q` there is a cut with two taxa or more on each side and ratio at least 2; with such cuts QMC terminates. |
| The Claim ✓ | [`Qmc.claim`](Qmc/Algorithm.lean#L476) | If the quartets are consistent with a tree and QMC finds at every step a split consistent with that step's quartets, it returns a tree consistent with the quartets. |
| Observation 8 ✓ | [`Qmc.observation8`](Qmc/MRP.lean#L218), [`Qmc.mrpScore_eq`](Qmc/MRP.lean#L268) | The character of a quartet has parsimony score 1 on a tree that satisfies the quartet, 2 otherwise; so the MRP score is `2\|Q\|` minus the quartets satisfied. |

## What the audit found

| | Finding |
| --- | --- |
| E6 | Observation 7 is false for `ε ≥ 1`: on the three quartet trees on four taxa, an exact MaxCut may return the empty cut at `α = 2`, and the bisection never runs. It holds for `0 < ε < 1`, and for every `ε > 0` when the first MaxCut returns a nonempty cut. |
| E5 | Step 3 of Parametric MaxCut returns "the perfect cut found", which can have a bad edge: on `ab\|cd, ab\|ce, ac\|de` the doubling ends above `\|E_g\|` with a cut of ratio `ρ* = 10` and one bad edge. |
| E10 | On Fig. 10, Parametric MaxCut returns a split of the tree, not the erroneous cut the text describes: the splits `{1,2}` and `{5,6}` have ratio 6, the cut `{3,4} \| {1,2,5,6}` 5. The caption holds for MaxCut at `0 < α < 4`. The phenomenon the section describes does occur on another tree, and on Moan and Rusinko's linked system 12\|35, 13\|45, 14\|56, where the only cut of largest ratio is not a split of the tree the quartets define. |
| E9 | The Claim's proof inducts on the number of splits of the tree, which needs the split found to be a split of that tree; the Claim holds by induction on the recursion. |
| E8 | "It can be shown that there are always nonsingleton cuts with ratio at least 2": no proof is given; it holds, by averaging over the cuts with two taxa on one side. |
| E3, E4, E12 | Observation 4 needs every taxon in a quartet, Observation 5 two taxa, and the claim on the RF rate trees with as many internal edges. |

The full list, with the misprints and typos, is in [REPORT.md](docs/Qmc/REPORT.md), with the
paper's place in the literature. The proofs follow the paper's arguments, but for the Claim (E9)
and the runs of Observation 7 that end at step 3 or whose first MaxCut returns the empty cut (E6)
([REPORT.md](docs/Qmc/REPORT.md), Section 7).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, with
  what it uses in the libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites ([`docs/Qmc/paper_routes.tsv`](docs/Qmc/paper_routes.tsv), written from the
  text, since the paper has no TeX source), with the differences recorded in
  [`docs/Qmc/route_differences.tsv`](docs/Qmc/route_differences.tsv).
- Comparator accepts the Solution, with the NanoDa and the Lean kernels.
- The hypotheses of the main results can be met: QMC with a divide step that picks consistent splits
  returns a tree consistent with every consistent set of quartets ([`Qmc.qmc_consistentDivide`](Qmc/Algorithm.lean#L634)), and
  the trees of Observation 8 exist ([`Qmc.isPhylogeneticTree_star`](Qmc/MRP.lean#L291)).
- AI agents reviewed the statements against the paper before the proofs, compared the proofs with
  the paper's, and checked the findings of the audit against the paper. No person has reviewed the
  formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Finite sets and sums, the real numbers, graphs and trees |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Trees as split families, quartet trees, the star tree, the `X`-trees of the Splits Equivalence Theorem |
| [lean4-phylo-combinatorics](https://github.com/formal-phylogenetics/lean4-phylo-combinatorics) | The hub's library |
| [lean4-phylo-qmc](https://github.com/formal-phylogenetics/lean4-phylo-qmc) | The divide and conquer framework of Quartet MaxCut (`PhyloQmc/Amalgamation/`: the quartet graph, the cases of a quartet after a split, the subproblems with an artificial taxon and their join) |

## Palomar

[`palomar/Qmc/`](palomar/Qmc) holds the submission: [`Challenge.lean`](palomar/Qmc/Challenge.lean)
(the statements, in Mathlib's vocabulary, with the definitions copied from
[`Qmc/Defs.lean`](Qmc/Defs.lean)), [`Solution.lean`](palomar/Qmc/Solution.lean) (their proofs, from
the library, through [`Qmc/Bridge.lean`](Qmc/Bridge.lean)) and
[`comparator.json`](palomar/Qmc/comparator.json). To compare them:

```sh
lake env lake comparator --config=palomar/Qmc/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloCombinatorics
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Qmc/paper_routes.tsv --accept docs/Qmc/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The audit reads every module of the required libraries,
which the third command builds.

## Layout

| Path | Holds |
| --- | --- |
| [`Qmc/Graph.lean`](Qmc/Graph.lean) | The quartet graph, its cuts, the cases of a quartet after a partition, Observation 1, Eq. 1 |
| [`Qmc/Ratio.lean`](Qmc/Ratio.lean) | The edge ratio, Observations 2-6, Corollaries 1-2 |
| [`Qmc/Parametric.lean`](Qmc/Parametric.lean) | Parametric MaxCut on `G(Q)`, Observation 7, Corollary 3 |
| [`Qmc/Algorithm.lean`](Qmc/Algorithm.lean) | QMC, its termination, the Claim |
| [`Qmc/Examples.lean`](Qmc/Examples.lean), [`Qmc/ShortQuartets.lean`](Qmc/ShortQuartets.lean) | Figs. 2, 4-8 and 10, short quartets, and the counterexamples |
| [`Qmc/MRP.lean`](Qmc/MRP.lean), [`Qmc/Basic/`](Qmc/Basic) | Observation 8 and MRP; the parsimony score ([README](Qmc/Basic/README.md)) |
| [`Qmc/Evaluation.lean`](Qmc/Evaluation.lean) | The measures of Section 3 |
| [`Qmc/Defs.lean`](Qmc/Defs.lean), [`Qmc/Bridge.lean`](Qmc/Bridge.lean) | The Challenge's definitions in Mathlib's vocabulary, with Parametric MaxCut itself, and their agreement with the library's |
| [`palomar/Qmc/`](palomar/Qmc) | The Palomar submission |
| [`docs/Qmc/`](docs/Qmc) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- QMC extends the rooted triplet MaxCut of Snir and Rao (2006) to quartets; its sequel (Snir, Rao
  2012) and weighted QMC (Avni, Cohen, Snir 2015) refine it, and TREE-QMC (Han, Molloy 2023) builds
  on its framework, which the library of the QMC family, lean4-phylo-qmc, holds. The paper's place
  in the literature, and what could come next: [REPORT.md](docs/Qmc/REPORT.md), Sections 10 and 11.
- The author of the formalization is The-Anh Vu-Le. It was written with Claude Code, with Claude
  Opus 5.5, following the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper)
  procedure; no person has reviewed the proofs yet. How it was made:
  [CREDITS.md](docs/Qmc/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
