# Centered Maximal Averages of a Box

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07597v1](https://hexagonmath.org/2612.07597v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/a57c499acc97218086e40aa3071800f4decf76f2/Papers/centered-maximal-averages-of-a-box).
The earlier proof work involved AI assistance. OpenAI AI agents
helped prepare independent Challenge statements, migrate the proofs, adapt the code
to the target Lean and Mathlib versions, and run automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PTZ.R363.theorem_1_1_upper`
- `PTZ.R363.theorem_1_1_sharp`
- `PTZ.R363.cube_case`
- `PTZ.R363.fixed_time_law`
- `PTZ.R363.lemma_3_1_probability`
- `PTZ.R363.lemma_3_1_occupation`
- `PTZ.R363.loss_derivative`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Clean source and all-module builds, 7 comparison and 49 auxiliary axiom checks,
and sandboxed Comparator 0.2.0 with all four kernels passed locally.
No registry entry or human review is claimed.

## Exact source migration

The independently accepted original proof is PTZ-Lean commit
`a57c499acc97218086e40aa3071800f4decf76f2`, sub-tree
`4464134b1c7fb56565ca6f05b2e04c0adfb98d5a`. The submitted source SHA-256 is
`fb0a14c72059e92befb08c2a01b32f2979b3e6af14cef9f256b06c364b024bf6`, independently
matched to the locked v1 source. Seven stated targets cover both numbered results,
strict level sets, the cube consequence, actual independent exponential/Bernoulli
fixed-time joint law, and actual fixed-spatial-point loss derivative.
See SOURCE-MAPPING.tsv and STATEMENT-ALIGNMENT.md.
