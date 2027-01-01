# Free group ball projections: uniform bounds only at the Hilbert exponent

Paper: Yibo Peng, Haotian Tang and Zhihao Zheng, [Hexagon 2612.09836v1](https://hexagonmath.org/2612.09836v1).

This artifact formalizes the nine numbered mathematical environments of the fixed public version, including the ordinary and completely bounded lower bounds and the Hilbert-exponent boundedness equivalence of Theorem 1.1. There are 34 comparator targets (some original numbered environments have multiple formal declarations).

For Lemma 3.1 the artifact includes arbitrary discrete base groups, trace-1/k projections, exact word laws, freeness, angle law and joint moments. For Lemma 5.1 it includes physical Bochner finite-exponent completions, arbitrary orthogonal-index fields and the normal von Neumann algebra infinity endpoint with compatible finite-p fields. The formal scope is not restricted to finite-group/cyclic-group or norm-Bochner approximation models.

## Verification

- Lean 4.38.0-rc2; Mathlib commit `b388042a3844422c2f0c29bb40a8c3c0595befce`.
- Independent clean proof-side compilation: 330/330 modules, 6,458 project declarations, 71,973 recursively reachable constants. Only `propext`, `Classical.choice`, `Quot.sound` occur as axioms.
- Separate official Lean Comparator 0.2.0 cold run: sandboxed, accepted, 34/34 designated theorems; six processing stages, both comparers and all four kernel modes succeeded.
- `Challenge` contains explicit statement holes for comparison, not accepted proof bodies. `Solution` imports the actual proof modules, which contain no admitted statements; all theorem dependencies satisfy the permitted standard axioms.
- The exact source and previous independent verification receipts are indexed under [verification](verification/). The frozen candidate README is retained for the historical manifest; its statement that cold verification is still required has been superseded by the actual subsequent successful cold runs.

From this directory, use the pinned toolchain and dependencies. For normal proof construction: `lake build R587 Solution`. For the independent official verifier, install the compatible official Comparator 0.2.0 tooling and use `lake comparator --paranoid --json`. The challenge is intentionally not a standalone proved library.

No external registration, human review, or Palomar acceptance is claimed by these local verification receipts.
