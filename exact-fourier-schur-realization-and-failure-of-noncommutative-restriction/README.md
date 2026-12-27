# Exact Fourier–Schur realization and failure of noncommutative restriction

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07739v1](https://hexagonmath.org/2612.07739v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/9563ef45dfe9f2cd4c8b1e89092f163656ec4e05/Papers/exact-fourier-schur-realization-and-failure-of-noncommutative-restriction).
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

- `PalomarR407.exact_realization`
- `PalomarR407.failure`
- `PalomarR407.local_overlap`
- `PalomarR407.fundamental_domain`
- `PalomarR407.trace_identification`
- `PalomarR407.remark_4_1`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

The 36 Lean source modules passed two independent clean source builds,
including all six comparison targets and 204 auxiliary axiom checks. The
sandboxed Comparator v0.2.0 accepted all six stages, both statement comparers
and all four kernel checks on 2026-12-27. The exact checked source commit is
`91c792f37a741a5573da187216232ddabc87de71`. No Palomar registry entry or
independent human review is claimed.

## Exact source migration

The independently accepted original proof is PTZ-Lean commit
`9563ef45dfe9f2cd4c8b1e89092f163656ec4e05`, sub-tree
`00114552f216aafd5cdfdf111fb7b9556c537134`. The independent statements retain all
original numbered results, including the original quantifiers and exact objects.
The prior grouping/fragment map describes the layout conversion before
the current toolchain migration; it does not assert final line offsets.
See SOURCE-MAPPING.tsv, PRIOR-GROUP-LAYOUT.json and STATEMENT-ALIGNMENT.md.
