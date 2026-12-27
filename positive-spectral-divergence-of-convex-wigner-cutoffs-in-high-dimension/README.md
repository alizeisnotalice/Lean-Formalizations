# Positive spectral divergence of convex Wigner cutoffs in high dimension

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.08059v1](https://hexagonmath.org/2612.08059v1)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/8ffdec1ae5883e61fe7d375d686cfecc0be67418/Papers/positive-spectral-divergence-of-convex-wigner-cutoffs-in-high-dimension).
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

- `PalomarR506.positiveSpectralDivergence`
- `PalomarR506.criticalVolumeFamily`
- `PalomarR506.noVolumeLoss`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

Clean source and all-module builds, 3 comparison and 38 auxiliary axiom checks,
and sandboxed Comparator 0.2.0 with all four kernels passed locally.
No registry entry or human review is claimed.

## Full manuscript migration

The source proof snapshot is public PTZ-Lean commit
`8ffdec1ae5883e61fe7d375d686cfecc0be67418`, tree
`3ef0c41e1d79dc5d6a73106636634495af4d0a0c`. See
`SOURCE-MAPPING.tsv` for every migrated Lean file and its source checksum.
The independent Challenge and Solution each contain the actual
Theorem 1.1 (both clauses) and both Section 5 volume conclusions.
The general strict obstruction includes all real exponents below
`(2d−7)/(4d)`, and the witness body has nonempty interior.
