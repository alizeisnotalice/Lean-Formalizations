# Divergent logarithmic corrections and two-generator ideals in H∞

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07746v1](https://hexagonmath.org/2612.07746v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/6bc15593dfdf9baf5500d24d0b6151af8a45807f/Papers/divergent-logarithmic-corrections-and-two-generator-ideals-in-h-infinity).
Earlier proof and migration work involved AI assistance, including OpenAI Codex as
described in the previous migration records. The current migration uses OpenAI AI agents
to adapt the source to the pinned Lean and Mathlib versions and verify the independent
comparison statements, without invoking native Codex inference. Exact model identifiers
and historical allocations are not established. This is not a claim of human review.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PTZ.R427.theorem_1_1`
- `PTZ.R427.lemma_3_1`
- `PTZ.R427.theorem_6_1`
- `PTZ.R427.theorem_7_1`
- `PTZ.R427.proposition_7_2`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Clean source and all-module builds, 5 comparison and 32 auxiliary axiom checks,
and sandboxed Comparator 0.2.0 with all four kernels passed locally.
No registry entry or human review is claimed.

## Exact source migration

The independently accepted original proof is PTZ-Lean commit
`6bc15593dfdf9baf5500d24d0b6151af8a45807f`, sub-tree
`83b428e4f3e580b80196e83a0edbdcd6c65d6f8c`. The manuscript TeX SHA-256 is
`e35b52121db590e36ef68b4038b2858849d85a0a9f3c19755af95389e07d7115`.
The five comparison targets cover all numbered results, including the uniform
radial quadratic factorization and its sharpness, the finite and arbitrary
Hilbert-block estimates, and the integrable-profile infinite-output obstruction.
See SOURCE-MAPPING.tsv and STATEMENT-ALIGNMENT.md.
