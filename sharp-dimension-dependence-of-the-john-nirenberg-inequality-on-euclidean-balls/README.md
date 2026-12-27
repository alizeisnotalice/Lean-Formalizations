# Sharp dimension dependence of the John–Nirenberg inequality on Euclidean balls

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.06035v2](https://hexagonmath.org/2612.06035v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier Lean development](https://github.com/alizeisnotalice/euclidean-ball-john-nirenberg-lean/tree/bd123a09309b0b9b573f79727d1d5b08e81676cf).
AI assisted the earlier proof work. The current workflow uses OpenAI AI agents for independent Challenge statements, proof migration,
version adaptation and automated checks. No completed review or human verification
of the current port is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `Q18.sharp_dimension_dependence`
- `Q18.interior_exponential_estimate`
- `Q18.full_gaussian_oscillation`
- `Q18.compare_interior_means`
- `Q18.restore_prefactor`
- `Q18.local_level_set`
- `Q18.global_level_set`
- `Q18.variable_prefactor`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Clean source and all-module builds, 8 comparison and 16 auxiliary axiom checks,
and sandboxed Comparator 0.2.0 with all four kernels passed locally.
No registry entry or human review is claimed.
