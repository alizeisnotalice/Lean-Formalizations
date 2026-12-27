# Fourier flattening of uniformly perfect measures on finite-type curves

Formalization of the mathematical statements of [Hexagon 2612.08512v1](https://hexagonmath.org/2612.08512v1), by Yibo Peng, Haotian Tang and Zhihao Zheng.

The comparison statements are independently defined from the manuscript. The proof develops actual non-doubling measure flattening using the finite convolution inverse theorem, independent product geometry, compact finite-type derivative covers, positive full arc extensions, physical Fourier transport, and an unconditional thin-slab obstruction. The image theorem includes arbitrary finite curve families, stationary points and self-intersections. The converse excludes zero-diameter probabilities, as required in the source definition's quantitative nondegeneracy condition.

Lean and Mathlib are pinned by `lean-toolchain` and `lake-manifest.json`. The full mathematical development and all seven independent comparison statements have passed development Lean compilation; 507 auxiliary named direct guards use only standard axioms. Independent local source-only replays passed on 2026-12-28, with 7 independent targets and 514 distinct standard-axiom checks. Sandboxed Comparator 0.2.0 accepted both statement comparers and all four kernel checks. No remote registry acceptance or independent human review is claimed.

## Verification

Run `lake build`, followed by `lake comparator --paranoid --json` with the official compatible comparator. Only standard foundational Lean axioms are permitted by the comparator configuration. No registry or human-review claim is made.
