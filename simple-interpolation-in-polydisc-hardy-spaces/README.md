# Simple interpolation in polydisc Hardy spaces

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.08010v1](https://hexagonmath.org/2612.08010v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/8ffdec1ae5883e61fe7d375d686cfecc0be67418/Papers/simple-interpolation-in-polydisc-hardy-spaces).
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

- `PTZ.R466.theorem_1_1`
- `PTZ.R466.lemma_2_1`
- `PTZ.R466.lemma_3_1`
- `PTZ.R466.proposition_5_1`
- `PTZ.R466.remark_5_2`
- `PTZ.R466.remark_5_2_threshold`
- `PTZ.R466.proposition_6_1`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Two independent clean source exports were verified locally. All 56 Lean source modules and 53 recorded commands passed, with seven comparison targets and 874 auxiliary declarations (881 named direct axiom checks) using only the permitted standard axioms. Sandboxed Comparator v0.2.0 accepted all six stages, both statement comparers, and all four kernel checks on 2026-12-27 UTC. The evidence was frozen against source candidate `fd44db189b3de08b331dcfffcea0e5c267bf6099` (raw Comparator SHA-256 `be30cc8cad8e8145ff7b7ae4619b5de0cc8d6dbe0ca3c297e4416d1395ab1864`). This is local mechanical verification, not a remote registry entry or a human review.

## Exact source migration

The earlier proof snapshot is PTZ-Lean commit
`8ffdec1ae5883e61fe7d375d686cfecc0be67418`, sub-tree
`e64a03313569a75c05ba26c9468f0f4109f3fc35`. The exact v1 manuscript TeX SHA-256 is
`01b24533878fb6bd2400fe1bf20a907e5c9b54445ab5aa02b421b6c42ac9e223`.
The seven comparison targets cover all six numbered environments, including
both the power-reduction and unconditional threshold directions of Remark 5.2.
The earlier snapshot included the power reduction but did not supply the bidisc witness needed for the unconditional threshold. The current migration develops that witness using the cited Chalmoukis–Dayan and Blasco–Pott construction: true compressed finite quilts, repeated separated scales and reflected bidisc nodes, weighted kernel-row and normalized evaluation bounds; actual finite holomorphic polynomial tests obtained from the analytic Fejér half and the positive product Poisson kernel establish failure of every positive-exponent Hardy embedding. The positive interpolation receiver uses the source Hardy Banach realization, bounded synthesis and an invertible perturbation of the identity. This is a mathematical formalization of the cited negative construction, not a new priority claim. The prior grouping/fragment map describes the source layout conversion before
the current toolchain migration; it does not assert final line offsets.
See SOURCE-MAPPING.tsv, PRIOR-GROUP-LAYOUT.json and STATEMENT-ALIGNMENT.md.
