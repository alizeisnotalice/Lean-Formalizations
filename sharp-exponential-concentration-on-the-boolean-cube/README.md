# Sharp Exponential Concentration on the Boolean Cube

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07288v2](https://hexagonmath.org/2612.07288v2)

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/aef07f95a683b4b74fea1e94421d382445330460/Papers/sharp-exponential-concentration-on-the-boolean-cube).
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

- `PTZ.R274.polyanskiy_samorodnitsky`
- `PTZ.R274.finite_estimate`
- `PTZ.R274.uniform_entropy`
- `PTZ.R274.entropy_limit`
- `PTZ.R274.grid_minimizer`
- `PTZ.R274.split_product`
- `PTZ.R274.outside_ratio`
- `PTZ.R274.weight_comparison`
- `PTZ.R274.distance_ratio`
- `PTZ.R274.log_convexity`
- `PTZ.R274.nearby_transfer`
- `PTZ.R274.distance_product`
- `PTZ.R274.terminal_transfer`
- `PTZ.R274.block_transfer`
- `PTZ.R274.signed_to_square`
- `PTZ.R274.kernel_square`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.

## Migration status

The exact upstream source was independently replayed. This migration retains the
16 statement targets listed above and includes the original numbered-equation
axiom audit. The included verification script performs clean local replay and
sandboxed Comparator checks. No human review or registry entry is claimed.
