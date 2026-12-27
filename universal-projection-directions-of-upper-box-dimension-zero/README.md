# Universal Projection Directions of Upper Box Dimension Zero

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07287v2](https://hexagonmath.org/2612.07287v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/d6986b2cb4d6111ce5cca11463c2d94fc4b589ff/Papers/universal-projection-directions-of-upper-box-dimension-zero).
The original paper discloses OpenAI Codex; the earlier proof work also involved AI assistance.
OpenAI AI agents prepared independent Challenge statements, ported the earlier formalization
to the pinned Lean and Mathlib toolchain, and ran automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PalomarR339.universal_projection_directions`
- `PalomarR339.finite_branching_estimate`

Page 5 of the cited preprint describes the state of the Lean development at that time. The earlier Lean commit linked above and this port have separate verification histories.

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.
All 120 exact historical axiom queries and both independent theorem targets are
resolved by Lean. The verifier uses the pinned official batch `lake collect-axioms`,
with source locations preserved in `scripts/original-guards.json`.

## Migration status

Fresh independent builds passed all 28 local Lean source modules. The sandboxed Comparator 0.2.0 accepted all 2 listed comparison targets, and 120 auxiliary declarations passed standard-only direct axiom checks. No Palomar registry entry or human review is claimed.
