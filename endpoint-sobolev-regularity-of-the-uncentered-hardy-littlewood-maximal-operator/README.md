# Endpoint Sobolev regularity of the uncentered Hardy–Littlewood maximal operator

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07139v2](https://hexagonmath.org/2612.07139v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/084c94d8892cf2afff008c6cd15c1acab53069c9/Papers/endpoint-sobolev-regularity-of-the-uncentered-hardy-littlewood-maximal-operator).
The original manuscript includes its own AI-tool disclosure and earlier proof work
involved AI assistance. OpenAI AI agents prepared independent Challenge statements,
ported the proof development to the pinned Lean and Mathlib toolchain and ran
automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PTZ.R132.theorem_1_1`
- `PTZ.R132.theorem_1_2`
- `PTZ.R132.theorem_2_1`
- `PTZ.R132.lemma_3_1`
- `PTZ.R132.lemma_4_1`
- `PTZ.R132.proposition_5_1`
- `PTZ.R132.lemma_5_2`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.
The verifier checks all 25 original axiom queries, together with the listed independent
theorem targets, in Lean via the pinned official batch `lake collect-axioms`.
The exact source correspondence is recorded in `scripts/original-guards.json`.

## Migration status

All 55 Lean source modules passed the clean source build and all-module build,
including the seven comparison targets and 25 original auxiliary axiom checks.
The independent sandboxed Comparator v0.2.0 accepted all six stages on
2026-12-28. The exact checked source commit is
`6d3ef4bc5feef13d13574f6272cd224313f450ce`. No Palomar registry entry or
independent human review is claimed.
