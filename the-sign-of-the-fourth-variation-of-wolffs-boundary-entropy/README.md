# The sign of the fourth variation of Wolff's boundary entropy

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.02080v1](https://hexagonmath.org/2612.02080v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/cea7516b307a08104a229a54c88fef93aa44af43/Papers/the-sign-of-the-fourth-variation-of-wolffs-boundary-entropy).
The earlier proof work involved AI assistance. OpenAI AI agents helped prepare independent Challenge statements, migrate the proofs,
adapt the code to the target Lean and Mathlib versions, and run automated checks.
No completed review or human verification is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PalomarQ25.negative_fourth_variation`
- `PalomarQ25.positive_quadratic_feedback`

The [original development](https://github.com/alizeisnotalice/wolff-quartic-lean/tree/e346ce78a2b77bb59dd390ad8b707000771ad8fd) supplies the boundary integral proofs. The three Checks modules retain the type checks and the [query list](scripts/auxiliary.json) records axiom queries. The two comparison targets follow the statements on page 1. The derivation of the shape derivative identities is outside the formalized scope on page 4.

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Clean source and all-module builds, 2 comparison and 47 auxiliary axiom checks, and sandboxed Comparator 0.2.0 with all four kernels passed locally. No registry entry or human review is claimed.
