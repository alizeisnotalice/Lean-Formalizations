# Additive Energy on Varieties Without Real Lines

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07284v3](https://hexagonmath.org/2612.07284v3)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/95caa42ef0c3cabe10db35c048756fae5d2f006e/Papers/additive-energy-on-varieties-without-real-lines).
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

- `PalomarR163.theorem_1_1`
- `PalomarR163.lemma_2_1`
- `PalomarR163.lemma_3_1`
- `PalomarR163.proposition_3_2`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.
The verifier checks all 44 original axiom queries, together with the listed independent
theorem targets, in Lean via the pinned official batch `lake collect-axioms`.
The exact source correspondence is recorded in `scripts/original-guards.json`.

## Migration status

Fresh independent builds and the sandboxed Comparator 0.2.0 accepted all four listed comparison targets (including Proposition 3.2 in dimension k = 1). All 44 original axiom queries and four comparison targets passed standard-only direct axiom checks. No Palomar registry entry or independent human review is claimed.
