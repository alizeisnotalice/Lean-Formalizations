# Explicit factors for multilinear Kakeya with a first-power determinant weight

Lean formalization of [Hexagon 2612.08465v1](https://hexagonmath.org/2612.08465v1). All seven numbered conclusions and the unnumbered determinant-power necessity result in Section 7 have independent comparison statements. See [statement alignment](STATEMENT-ALIGNMENT.md) for the exact mathematical scope and correspondence.

The mathematical proof constructs the actual factors, the finite radial-isotropy update, Gaussian line variation and projected determinant estimates, normalized Hausdorff measure inverse charts, actual polynomial preimage bounds, and countable common-exception-set assembly. It does not assume the higher-dimensional area formula or an external Brascamp–Lieb factorization theorem.

## Build

Pinned toolchain: Lean 4.38.0-rc2, Mathlib b388042a3844422c2f0c29bb40a8c3c0595befce.

```sh
lake exe cache get
lake build
```

Two independent local clean-source replays passed for all seven numbered comparison targets, all 105 Lean source files and 745 unique named standard-axiom guards. Sandboxed Comparator 0.2.0 accepted all six stages, both statement comparers and all four kernel checks on 2026-12-28. No platform registration, Mathlib acceptance or human peer review is asserted.

The verification script is `scripts/verify.py`. It builds two separate clean exports of the pinned source, checks all 745 unique named declarations (seven independent comparison targets, every new public lemma/theorem, and the 33 reused matrix guards), and runs the official sandboxed Comparator with all comparers and kernels. The exact 481 original named audit query occurrences are retained in `scripts/author-guard-ledger.json`; their names are included in the batched axiom audit.

## Section 7 necessity supplement

The additional proof covers the necessity of the first determinant power, for every dimension at least two and every real exponent below one. It proves the actual intrinsic projected parallelotope volumes and common cylinder intersection, the exact atomic direction-measure quotient, and the absence of a finite constant. The three independent targets are listed separately in [comparator-necessity.json](comparator-necessity.json). The original seven-target configuration, proof files, and historical audit scripts are unchanged.

The original [immutable seven-target version](https://github.com/alizeisnotalice/Lean-Formalizations/tree/482270d0e94c5d5a782b51a71e3054bbb9b5a201/explicit-factors-for-multilinear-kakeya-with-a-first-power-determinant-weight) retains its two clean-source replays and original Comparator acceptance. All 105 original Lean source files were byte-matched against both historical cold-source trees. The supplement was built from newly added Lean source using the same pinned toolchain and previously verified dependencies. The proof module, independent Challenge, and Solution all built successfully, and 35 additional public proof declarations were checked against the three standard axioms. The two separately built target modules were exported and official Comparator 0.2.0 accepted the three new targets in sandboxed from-export mode with both statement comparisons, standard-axiom checks, and all four kernels. This is a supplementary independent export check, not a new full clean-source replay of the complete ten-target project.

See [supplement verification receipt](verification-necessity/README.md) for the actual verification scope and hashes; the large raw exports are retained separately rather than included in this repository. To build the new modules or repeat their full clean-source comparison:

```sh
lake build NecessityChallenge NecessitySolution
lake comparator --config comparator-necessity.json --paranoid --json
```

Use a fresh project checkout for the clean-source comparison, with the pinned dependencies. The original `scripts/verify.py` and original seven-target `comparator.json` describe the original immutable version; they are not the supplemental comparison recipe. No new external registration, human peer review, or Mathlib acceptance is claimed.
