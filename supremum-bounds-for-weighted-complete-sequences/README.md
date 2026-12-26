# Supremum Bounds for Weighted Complete Sequences

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07582v1](https://hexagonmath.org/2612.07582v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/f5cc0136d54d2e082a392f48f326d5a391f86f82/Papers/supremum-bounds-for-weighted-complete-sequences).
The earlier proof work involved AI assistance. OpenAI Codex and GPT-6.3 Astra agents
helped prepare independent Challenge statements, migrate the proofs, adapt the code
to the target Lean and Mathlib versions, and run automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The [Solution](Solution.lean) supplies proofs under the same names. [Comparator](comparator.json) selects the following
declarations.

- `R368.weighted_complete_sequence`
- `R368.tail_orthonormal_basis`
- `R368.compact_coefficient_domain`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.


The audit imports the completed Solution and checks all three comparison targets.
It also checks 33 earlier declarations listed in [the auxiliary audit](scripts/auxiliary.json).

The [repository index](../README.md) tracks registration separately from the local checks.
