# Explicit factors for multilinear Kakeya with a first-power determinant weight

Lean formalization of [Hexagon 2612.08465v1](https://hexagonmath.org/2612.08465v1). The seven numbered conclusions have independent comparison statements. See [statement alignment](STATEMENT-ALIGNMENT.md) for the exact mathematical scope and correspondence.

The mathematical proof constructs the actual factors, the finite radial-isotropy update, Gaussian line variation and projected determinant estimates, normalized Hausdorff measure inverse charts, actual polynomial preimage bounds, and countable common-exception-set assembly. It does not assume the higher-dimensional area formula or an external Brascamp–Lieb factorization theorem.

## Build

Pinned toolchain: Lean 4.38.0-rc2, Mathlib b388042a3844422c2f0c29bb40a8c3c0595befce.

```sh
lake exe cache get
lake build
```

Two independent local clean-source replays passed for all seven numbered comparison targets, all 105 Lean source files and 745 unique named standard-axiom guards. Sandboxed Comparator 0.2.0 accepted all six stages, both statement comparers and all four kernel checks on 2026-12-28. No platform registration, Mathlib acceptance or human peer review is asserted.

The verification script is `scripts/verify.py`. It builds two separate clean exports of the pinned source, checks all 745 unique named declarations (seven independent comparison targets, every new public lemma/theorem, and the 33 reused matrix guards), and runs the official sandboxed Comparator with all comparers and kernels. The exact 481 original named audit query occurrences are retained in `scripts/author-guard-ledger.json`; their names are included in the batched axiom audit.
