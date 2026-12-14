# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization and decided its setup:
  the divide and conquer framework moves up to the collection's root library, the parsimony score
  stays in this repository, each paper of the QMC family has a repository of its own, and the
  statements found false are formalized in their closest correct versions.
- Formalization: Claude Code 2.1.346 (VS Code extension, Claude Agent SDK) with Claude Opus 5.5
  (`claude-opus-5-5`) as the main session and as every sub-agent; one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection rooted at
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs. Sub-agents other than the writers reviewed the
  statements against the paper before the proofs, with every counterexample and example value
  recomputed by brute force; compared the formal proofs with the paper's; and checked every finding
  of the audit against the paper, with every number recomputed, and the report's account of the
  literature against the sources. Comparator compares the Challenge with the Solution.

## First formalization (2026-12-14)

How it was made:

- Setup and inventory: the main session read the published paper (it has no arXiv version and no
  TeX source; its algorithm listings are images), listed every claim with a label of its own
  ([`paper_routes.tsv`](paper_routes.tsv)), and found no later version or erratum. It moved the
  framework of quartet amalgamation that TREE-QMC's formalization had (the quartet graph, the cases
  of a quartet after a split, the join at the artificial taxa) up to the root library, on a branch
  for its next version, and pinned this repository to it.
- Statements: the main session wrote every definition and statement with `sorry`, the Challenge
  with its definitions in Mathlib's vocabulary, and the bridges between the two; a sub-agent
  reviewed them against the paper and found no wrong statement; the baseline was committed before
  the proofs. The maintainer agreed to the corrected versions of the false statements.
- Proofs: the main session proved Observation 1 and the results on the edge ratio. Four sub-agents,
  each in a worktree of its own, proved in parallel Parametric MaxCut (Observation 7, Corollary 3);
  QMC, its termination, the Claim and the bridges; the figures and the counterexamples; and
  Observation 8 with the parsimony score and the measures of Section 3. A fifth proved that the
  hypotheses of the Claim and of Observation 8 can be met. The main session compared each
  statement with the baseline and each proof's route with the paper's.
- Audit: a sub-agent compared the formal proofs with the paper's, and the proofs of Observations 5,
  6 and 7 were brought onto the paper's arguments and Corollary 2 restated as printed; another
  surveyed the literature.
  The main session wrote the report and the README; an independent sub-agent checked every finding
  against the paper and the account of the literature against the sources, and the main session
  applied its corrections, proving the sharper form of Observation 7 and the example of Moan and
  Rusinko's linked system that it led to. A sub-agent explored follow-up work and another checked
  it.
- Integration and checks: the main session committed each part after its checks, ran the axiom
  audit, the route check, Comparator and the cleanup, and wrote the Palomar files.

Figures, from the session transcript, from the start (2026-12-14 07:40 UTC-8) to the commit that
completed the report (d1f6066, 2026-12-14 09:34 UTC-8):

- elapsed time: 1.9 hours, in one session, including the time between the maintainer's messages;
- sub-agents: 13 (11 started by the main session, 2 by sub-agents), at most 5 running at once,
  with 2.8 hours of working time in all and 800 tool calls; tokens: 0.96 M output, 2.93 M input,
  126 M cache reads;
- main session: 325 tool calls; tokens: 0.54 M output, 0.88 M input, 186 M cache reads;
- model calls: Claude Opus 5.5, 321 in the main session and 730 in the sub-agents.

The figures count only the work recorded in the transcript, up to that commit; the maintainer's
time is not counted.
