# Aperture Thresholds for Gaussian Heat Square Functions

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07293v2](https://hexagonmath.org/2612.07293v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/57aa71fb21ff6fc708db9321392a0a856ea2a9e1/Papers/aperture-thresholds-for-gaussian-heat-square-functions).
The preprint discloses the use of OpenAI Codex, and the earlier proof work involved
AI assistance. The present migration uses OpenAI AI agents to maintain independent
Challenge statements, adapt the earlier proofs to the pinned Lean and Mathlib
versions, and conduct automated checks. The precise model history is not established.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PTZ.R245.theorem_2_1_threshold`
- `PTZ.R245.theorem_2_1_explicit`
- `PTZ.R245.gaussian_test`
- `PTZ.R245.theorem_2_1_critical`
- `PTZ.R245.theorem_2_1_supercritical`
- `PTZ.R245.theorem_2_1_uniform`
- `PTZ.R245.theorem_2_1_two`
- `PTZ.R245.gaussian_comparison`
- `PTZ.R245.energy_identity`
- `PTZ.R245.regularized_energy`
- `PTZ.R245.integrated_energy`
- `PTZ.R245.gaussian_formula`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Clean source and all-module builds, 12 comparison and 68 auxiliary axiom checks,
and sandboxed Comparator 0.2.0 with all four kernels passed locally.
No registry entry or human review is claimed.
