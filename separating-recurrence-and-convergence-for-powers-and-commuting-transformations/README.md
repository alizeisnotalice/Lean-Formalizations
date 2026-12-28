# Separating recurrence and convergence for powers and commuting transformations

## Original paper

Yibo Peng, Haotian Tang, Zhihao Zheng

[Hexagon 2612.08580v1](https://hexagonmath.org/2612.08580v1).

This formalization covers all ten numbered mathematical statements in the original paper. The original manuscript has not been changed.

## Lean formalization

Zhihao Zheng is the responsible maintainer. The code is licensed Apache-2.0; credited third-party proof sources retain their own notices and licenses.

The proof uses a genuine density Hales–Jewett theorem, an ordered-contradiction tensor decay estimate, exact integer and circle labels, an actual compact symbolic probability space, a universal parameter-convolution order induction, equal-weight extraction, full-prefix Banach Cesàro convergence, and actual joint ergodic decomposition preserving divergence. Cited external arguments are checked proof code, not axioms.

The independent Mathlib-only `Challenge.lean` states thirteen comparison endpoints for the ten numbered results. `Solution.lean` imports the actual proof implementation and never imports Challenge. Theorem 10.1 is represented by four endpoints to record its full convergence/parameter/mixture scope.

Pinned Lean 4.38.0-rc2 and Mathlib b388042a3844422c2f0c29bb40a8c3c0595befce. All nine dependencies are locked in lake-manifest.json. Two independent local clean-source replays passed, including all 203 Lean source modules and 1,541 unique standard-axiom guards. Sandboxed Comparator 0.2.0 accepted all thirteen comparison targets, six stages, both statement comparers and all four kernel checks on 2026-12-28. No remote registration or human review is claimed.

See STATEMENT-ALIGNMENT.md for the exact numbered-environment crosswalk and THIRD-PARTY-NOTICES.md for the actual source provenance.

```sh
lake exe cache get
lake build
lake comparator --paranoid --json
```

From a clean Git checkout, `python3 scripts/verify.py /absolute/new/output-directory` runs the reproducible independent cold source and sandboxed Comparator checks with direct axiom auditing. It requires the pinned toolchain and platform sandbox.
