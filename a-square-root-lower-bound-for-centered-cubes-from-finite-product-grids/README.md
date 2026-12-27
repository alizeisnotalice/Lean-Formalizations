# A Square-Root Lower Bound for Centered Cubes from Finite Product Grids

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.03476v1](https://hexagonmath.org/2612.03476v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/ffa50f261c2032b4648293e370d160c8652bf1e3/Papers/a-square-root-lower-bound-for-centered-cubes-from-finite-product-grids).
The earlier proof work involved AI assistance. OpenAI AI agents
helped prepare independent Challenge statements, migrate the proofs, adapt the code
to the target Lean and Mathlib versions, and run automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PalomarQ21.centered_cube_lower_bound`
- `PalomarQ21.finite_grid_lower_bound`
- `PalomarQ21.transition_probability`
- `PalomarQ21.short_range_ballot`
- `PalomarQ21.long_range_tail`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

The six audit modules retain their example statements. The [query list](scripts/auxiliary.json) records the corresponding axiom checks. The verification script runs these in addition to the five comparison targets.

## Migration status

The separate Solution supplies the five comparison declarations. The reproduction command checks the full
source and the original audit declarations, then independently compares Challenge and Solution. No registry
entry or human review is claimed.
