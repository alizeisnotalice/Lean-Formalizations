# Capacity in Drury–Arveson Space

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07285v3](https://hexagonmath.org/2612.07285v3)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/5547d3894961b527dd9b1221aadef4aabeea79ca/Papers/capacity-in-drury-arveson-space).
The earlier proof work involved AI assistance. OpenAI Codex and GPT-6.3 Astra agents
helped prepare independent Challenge statements, migrate the proofs, adapt the code
to the target Lean and Mathlib versions, and run automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The [Solution](Solution.lean) supplies proofs under the same names. [Comparator](comparator.json) selects the following
declarations.

- `PTZ.R144.theorem_1_1`
- `PTZ.R144.lemma_2_1`
- `PTZ.R144.lemma_2_2`
- `PTZ.R144.lemma_3_1`
- `PTZ.R144.lemma_3_2`
- `PTZ.R144.proposition_3_3`
- `PTZ.R144.lemma_4_1`
- `PTZ.R144.proposition_5_1`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.


The [repository index](../README.md) tracks registration separately from the local checks.
