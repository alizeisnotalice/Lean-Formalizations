# Strict monotonicity of normalized point evaluation constants for circle polynomials

Lean 4 formalization of the two numbered theorems of [the original v1 manuscript](https://hexagonmath.org/2612.08533v1) by Yibo Peng, Haotian Tang, and Zhihao Zheng.

The source includes actual unrestricted circle and disk polynomial point evaluation, convex minimization, circle roots and differentiation, the periodic conformal geometry (including the unequal seam), exact comparisons for each exponent regime, low degree calculations, and the independent strict disk comparison. Challenge.lean states the original claims; Solution.lean establishes them. See [statement alignment](STATEMENT_ALIGNMENT.md).

The project pins Lean 4.38.0-rc2 and an exact Mathlib revision. To build, run:

    lake exe cache get
    lake build

The comparison target list and permitted foundational axioms are in comparator.json. Two independent local clean source replays succeeded on the pinned toolchain. The first built all 285 Lean modules and audited 1,720 unique declarations (2 comparison targets and 1,718 auxiliary guards) using only standard axioms. Official sandboxed Comparator 0.2.0 accepted all six stages, both statement comparers and all four kernels. No remote registry entry or human peer review is claimed. The unnumbered Paley–Wiener application is outside the two numbered comparison targets.
