# A three-level proof of the dimension-free John–Nirenberg inequality for cubes

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.05986v2](https://hexagonmath.org/2612.05986v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier Lean development](https://github.com/alizeisnotalice/john-nirenberg-lean/tree/2654e94e5a836340e56eef55e289d69620d6646a).
AI assisted the earlier proof work. The current workflow uses OpenAI Codex and
GPT-6.3 Astra agents for independent Challenge statements, proof migration,
version adaptation and automated checks. No completed review or human verification
of the current port is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The [Solution](Solution.lean) supplies proofs under the same names. [Comparator](comparator.json) selects the following
declarations.

- `Q19.theorem_1_1`
- `Q19.proposition_2_1`
- `Q19.proposition_3_1`
- `Q19.proposition_3_2`
- `Q19.proposition_3_3`
- `Q19.lemma_3_4`
- `Q19.remark_3_5`
- `Q19.lemma_4_1`
- `Q19.lemma_4_2`
- `Q19.lemma_5_1`
- `Q19.lemma_5_2`
- `Q19.lemma_6_1`
- `Q19.lemma_6_2`
- `Q19.lemma_7_1`
- `Q19.lemma_7_2`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.


The [repository index](../README.md) tracks registration separately from the local checks.

## Earlier source and supporting materials

The [original mirrored project](https://github.com/alizeisnotalice/Lean-Formalizations/tree/853e7658797b49e2eadae51141756bf24b057da5/a-dimension-free-john-nirenberg-inequality-for-cubes)
uses Lean 4.36. Its [project website](https://alizeisnotalice.github.io/john-nirenberg-lean/),
[blueprint](https://alizeisnotalice.github.io/john-nirenberg-lean/blueprint/) and
[statement map](RESULT_MAP.md) give background on the proof.
The preserved REPRODUCE.md, SHA256SUMS, verification logs, and earlier build tools
describe that snapshot. Use the reproduction command above for the Palomar port.
[The current statement map](STATEMENT-ALIGNMENT.md) lists the 14 numbered results
and Remark 3.5. The independent comparison covers all 15 targets.
