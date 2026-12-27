# Dimension-Free Variation and Jumps for Rough Singular Integrals

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07289v2](https://hexagonmath.org/2612.07289v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/33e81b0da0f6455a48992ca3eca9141b96d01a57/Papers/dimension-free-variation-and-jumps-for-rough-singular-integrals).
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

- `PTZ.R324.theorem_2_1`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Independent clean source validation passed for the selected target and all 25 Lean modules. All 103 documented commands and 68 direct named axiom checks (one target and 67 auxiliary declarations) passed using only the permitted standard axioms. Actual sandboxed Comparator v0.2.0 accepted all six stages, both statement comparers and all four kernel checks on 2026-12-27 UTC. Source candidate `4540317d0c124fc7133713b7dc060975662bebc6`; raw Comparator SHA-256 `e697e1f40ad9484e5577929f2f576e6e7e79bdb5453f5d9aef1c17bd5c4a4dcf`. No remote registry entry or human review is claimed.
