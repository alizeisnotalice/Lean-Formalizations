# A single window for STFT phase retrieval on every affine lattice

Formalization of the five numbered results in [Hexagon 2612.08525v1](https://hexagonmath.org/2612.08525v1).

- Theorem 1.1: the literal explicit radial, strictly positive, analytic Schwartz window and phase retrieval on every full-rank affine lattice after every finite deletion.
- Theorem 1.2: the prescribed time-tail positive analytic window and dense Gδ retrieval classes in complex and real L² and the nonnegative real cone.
- Proposition 4.1: the prime-square-root projection guarantee and sharp counterexample for every set of at most 3d slopes.
- Theorem 5.1: the actual supported-signal Gram optimization and its exact limiting criterion.
- Proposition 5.2: nested rational boxes, the finite-coordinate Gram cuts, actual sample perturbation, and the countable dense H¹ trial family.

## Verification

Pinned Lean 4.38.0-rc2 and Mathlib commit b388042a3844422c2f0c29bb40a8c3c0595befce.
Challenge.lean independently imports only Mathlib and contains the literal mathematical statements.
Solution.lean imports the original actual proof modules and a separate declaration-only
facade with an identical statement prefix, never Challenge. The duplicate declarations
ensure identical kernel-exported constants and instances, without importing proof modules into Challenge.
All five numbered results are represented by nine independently stated targets. Two independent local clean source replays and all 321 distinct standard-axiom guards passed on 2026-12-28. Sandboxed Comparator 0.2.0 accepted both statement comparers and all four kernel checks. The separate unnumbered finite-quadratic-phase construction and compact-support category corollary are not comparison targets. No remote registration or independent human review is claimed.
The reproducible verification command, from a committed source checkout, is:

    python3 scripts/verify.py /absolute/path/to/new-verification-directory

The only permitted ordinary kernel axioms are propext, Classical.choice, and
Quot.sound. See [statement alignment](STATEMENT-ALIGNMENT.md) for scope.
