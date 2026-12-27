# Sharp Cardinality Bounds for Directional Maximal Operators

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07740v1](https://hexagonmath.org/2612.07740v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/451734d37e3afd7b5876ddc6ccdf1a86535c758f/Papers/sharp-cardinality-bounds-for-directional-maximal-operators).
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

- `PalomarR411.theorem_1_1`
- `PalomarR411.theorem_1_2`
- `PalomarR411.theorem_1_3`
- `PalomarR411.lemma_3_1`
- `PalomarR411.fixed_offsets`
- `PalomarR411.common_bv`

Section 8 uses one fixed threshold shared by all directions and one common right-continuous complex symbol of bounded variation. The [audit queries](scripts/auxiliary.json) include the earlier statement checks and the Section 8 checks.

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

A fresh local source build passed all 24 Lean modules. Six independent comparison targets (including both Section 8 statements) and 288 auxiliary named declarations passed standard-only axiom checks. Sandboxed Comparator 0.2.0 accepted all six targets, both statement comparers and all four kernel checks. No registry entry or independent human review is claimed.

## Exact source migration

The primary independently accepted original proof is PTZ-Lean commit
`451734d37e3afd7b5876ddc6ccdf1a86535c758f`, sub-tree
`fd76d627f5acc1efc84c0e8f35a254a64077afb6`, containing the full Section 8.
The later public commit `8d9ef9a397f397cb688c9b15b2f3828bb9ac90f6` retains
185 byte-identical Lean files from that baseline but omits the Section 8
implementation and audit. This migration uses the complete primary version and
retains both actual Section 8 statements as independent Comparator targets.
It does not make changes to the original public source repository.
See SOURCE-MAPPING.tsv, PRIOR-GROUP-LAYOUT.json and STATEMENT-ALIGNMENT.md.
