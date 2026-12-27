# Riesz Transforms in Ball and Cube BMO

[Hexagon 2612.07294v2](https://hexagonmath.org/2612.07294v2) · §1, p. 1 · Theorem 1.1 · `PTZ.R248.theorem_1_1`

One pair of absolute constants c, C > 0 works for every d ≥ 1, for Euclidean balls and axis-parallel cubes, and for p ∈ {1,2}. The L∞ to BMOₚ norms satisfy

$$
c\sqrt{\log(d+2)}\le \|R_1\|\le \|R\|\le C\sqrt{\log(d+2)}.
$$

The first coordinate has Lean index zero. The full vector has Euclidean norm. Both the mean and the centered Lᵖ oscillation use normalized Lebesgue measure, over all centers and positive radii or half side lengths.

The target uses `RCLike` scalars. The kernel is $\Gamma((d+1)/2)\,x/(\pi^{(d+1)/2}\|x\|^{d+1})$. Before taking the principal value, `truncation` subtracts the kernel at −y for ‖y‖ > 1 inside the integral. This fixes the additive constant discussed on p. 1. Centered oscillation is independent of that choice.

The operator norm covers the entire closed unit ball of L∞. For each input, `IsRiesz` specifies a locally integrable vector representative given almost everywhere by the principal value. If every input has such a representative, `opNorm` takes the supremum of the centered BMOₚ seminorms over all inputs and representatives after projection to the first coordinate or to the full vector. If any input lacks a representative, the definition assigns +∞. The finite upper bound therefore enforces the full domain. This convention gives the same chain of estimates as explicitly requiring full domain coverage alongside the bounds. The statement assumes no convergence hypothesis.

Theorem 1.1 is the sole numbered result. The subsequent numbered equations are steps of the proof.

This map describes the statements only. The proofs in `Challenge.lean` are left open for comparison.

- PDF SHA-256 `ccf62fde62d298d18b4ef29a51c5381c8b0d80e559cf834d46686507f7053321`
- `Challenge.lean` SHA-256 `76138f07be67ce7685b8f6cdf02845a0990672010edef75feddd3092c3082fb1`
