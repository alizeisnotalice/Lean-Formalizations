# Fourier gaps and exact low-degree projections of monotone Boolean functions

Lean 4 formalization of all five numbered results in the [original v1 manuscript](https://hexagonmath.org/2612.08577v1) by Yibo Peng, Haotian Tang, and Zhihao Zheng.

The project contains the actual Walsh expansion, fourth-moment and positive-square bounds, sharp upper-gap argument, exact random partial-table construction, finite-dimensional convex correction, integer reserve construction and exact rounding, balanced examples, and matching entropy count. The finite integer switch is proved for arbitrary admissible degree; the original supplementary Python checks for degrees 0 through 5 are also retained in `certificates/`.

`Challenge.lean` contains five statements independent of the proof library. `Solution.lean` proves the same statements. See [statement alignment](STATEMENT_ALIGNMENT.md).

Pinned toolchain: Lean 4.38.0-rc2; the exact Mathlib revision and transitive package revisions are recorded in the manifest.

    lake exe cache get
    lake build
    lake comparator --paranoid --json

The exact source-bound guard ledger and two-export verifier are in `scripts/`. To replay the supplementary certificate:

    python3 -B certificates/replay.py

Two independent local clean source replays succeeded on the pinned toolchain. The first built all 100 Lean modules and audited 923 unique declarations (5 comparison targets and 918 auxiliary guards) using only standard axioms. The original supplementary finite certificates were replayed twice. Official sandboxed Comparator 0.2.0 accepted all six stages, both statement comparers and all four kernels. No remote registry entry or human peer review is claimed.
