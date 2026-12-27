# Weak Endpoint Lower Bounds for Higher Riesz Vectors

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07585v1](https://hexagonmath.org/2612.07585v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/9e4bca3441f9e0f2f921cec3dca064febfbeac17/Papers/weak-endpoint-lower-bounds-for-higher-riesz-vectors).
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

- `PalomarR356.vector_endpoint`
- `PalomarR356.point_mass`
- `PalomarR356.scalar_order`
- `PalomarR356.strong_growth`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

A fresh local source build passed all 27 modules. The four independent comparison
targets and 104 auxiliary named declarations were checked with only standard axioms.
Sandboxed Comparator 0.2.0 accepted all four targets, including both statement
comparers and all four kernel checks. No registry entry or independent human review
is claimed.

## Exact source migration

The independently accepted original proof is PTZ-Lean commit
`9e4bca3441f9e0f2f921cec3dca064febfbeac17`, sub-tree
`459ba22daa825a96db41693d35cffcf3ab30adc1`. The exact v1 manuscript TeX SHA-256 is
`d5da5ecc8e958a75d20267a39c26e8b982f26b9ac2931aeee2ea8a7d1839bc61`.
Four comparison targets cover all numbered statements: the vector isometry and
weak endpoint comparisons with exact dimension asymptotic, the general finite-list
point-mass bound, the scalar-order estimate, and strong near-endpoint lower growth.
The prior grouping/fragment map does not assert final line offsets.
See SOURCE-MAPPING.tsv, PRIOR-GROUP-LAYOUT.json and STATEMENT-ALIGNMENT.md.
