# A uniform upper bound for acute sets

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.05506v1](https://hexagonmath.org/2612.05506v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/230180f9b139ce650644f017cf9104a943d90713/Papers/a-uniform-upper-bound-for-acute-sets).
The earlier proof work involved AI assistance. OpenAI AI agents helped prepare independent Challenge statements, migrate the proofs,
adapt the code to the target Lean and Mathlib versions, and run automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PalomarQ20.theorem_1_1`
- `PalomarQ20.lemma_2_1`
- `PalomarQ20.lemma_2_2`
- `PalomarQ20.lemma_2_3`
- `PalomarQ20.proposition_3_1`
- `PalomarQ20.lemma_4_1`
- `PalomarQ20.lemma_4_2`
- `PalomarQ20.proposition_5_1`
- `PalomarQ20.proposition_6_1`

The Python program in Appendix A concerns the rational computation in Section 7. The comparison includes the geometric and probabilistic statements as well as the strict cardinality bound.

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

A fresh local source build passed all 162 Lean modules. Nine independent comparison targets and 59 auxiliary named declarations passed standard-only axiom checks. Sandboxed Comparator 0.2.0 accepted all nine targets, both statement comparers and all four kernel checks. No registry entry or independent human review is claimed.
