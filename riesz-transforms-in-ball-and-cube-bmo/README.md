# Riesz Transforms in Ball and Cube BMO

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07294v2](https://hexagonmath.org/2612.07294v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/9e0dd39a8169014f6a64ccffc37dcaac0ad41794/Papers/riesz-transforms-in-ball-and-cube-bmo).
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

- `PTZ.R248.theorem_1_1`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

All 24 Lean source modules passed independent clean source builds, including
Theorem 1.1 and 178 auxiliary axiom checks. The local sandboxed Comparator
v0.2.0 accepted all six stages on 2026-12-28. The exact checked source commit is
`ddbd54fe937009a3d82853924be9782a1351feb1`. No Palomar registry entry or
independent human review is claimed.
