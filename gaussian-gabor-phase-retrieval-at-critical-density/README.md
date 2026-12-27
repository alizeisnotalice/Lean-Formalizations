# Gaussian Gabor Phase Retrieval at Critical Density

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07571v1](https://hexagonmath.org/2612.07571v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/ba6a81258a0e3c01134c361af99dfbe069417245/Papers/gaussian-gabor-phase-retrieval-at-critical-density).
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

- `PalomarR366.latticeTrichotomy`
- `PalomarR366.frameUniquenessGdelta`
- `PalomarR366.zakSimpleZero`
- `PalomarR366.heatBoundary`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Independent clean source validation passed for all 62 Lean modules (18,587 Lake jobs), four selected targets and 46 auxiliary declarations. All 103 documented commands and 50 direct named axiom checks passed using only the permitted standard axioms. Sandboxed Comparator v0.2.0 accepted all six stages, both statement comparers and all four kernels on 27 December 2026 UTC. Exact source candidate `e63a165b58179af34822605808e321744faf2943`; raw Comparator SHA-256 `1cc132921898d227ef0da5b4b6dccd9d400ec642a07a74e478d30c6a69e54154`. This is local mechanical verification, not a remote registry entry or human review.
