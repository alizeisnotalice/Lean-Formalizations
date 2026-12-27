# Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07283v3](https://hexagonmath.org/2612.07283v3)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/63c8dec5dc296227a64e89e3e19e40b59f5cc648/Papers/sharp-growth-and-the-orlicz-endpoint-in-l-epingle-s-inequality).
The preprint discloses OpenAI Codex and OpenAI ChatGPT. The earlier proof work involved
AI assistance; OpenAI AI agents prepared the independent Challenge statements, ported
the proof development to the pinned toolchain and ran automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PalomarR256.theorem_1_1`
- `PalomarR256.theorem_1_2`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.
The exact historical audit contains 420 original query occurrences (401 distinct
declarations) plus both independent theorem targets. The original query ledger
records their old and new source locations. The verifier resolves all names in
Lean and invokes the pinned official batch `lake collect-axioms` on the complete
proof environment.

## Migration status

A fresh local source build passed all 21 Lean modules. Two independent comparison targets and 401 historical named declarations passed standard-only axiom checks (403 unique names). Sandboxed Comparator 0.2.0 accepted both targets, both statement comparers and all four kernel checks. No registry entry or independent human review is claimed.
