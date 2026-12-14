# QMC (Snir, Rao 2010), in Lean

A Lean 4 formalization, in progress, of Snir, Rao (2010), "Quartets MaxCut: A Divide and Conquer Quartets Algorithm", <https://doi.org/10.1109/TCBB.2008.133>.

This paper belongs to the hub [lean4-phylo-combinatorics](https://github.com/formal-phylogenetics/lean4-phylo-combinatorics) (The combinatorics of phylogenetic trees and networks), in the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
