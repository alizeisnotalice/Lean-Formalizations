# Gaussian Gabor Phase Retrieval at Critical Density

[Hexagon 2612.07571v1](https://hexagonmath.org/2612.07571v1) · Namespace `PalomarR366`

| PDF | Result | Lean target and scope |
| --- | --- | --- |
| p. 1 | Theorem 1.1 | `latticeTrichotomy` covers every full-rank planar lattice of covolume v. For v < 1 the uniqueness set is dense Gδ with dense meagre complement. For v = 1 it is closed, nowhere dense, contains zero and some nonzero signal, and satisfies (1.1) as an equivalence for every nonzero signal. For v > 1 it is empty. |
| p. 2 | Lemma 2.1 | `frameUniquenessGdelta` gives the Gδ conclusion for any bounded complex-linear map from a separable complex Hilbert space into ℓ²(J), with J countable and a positive uniform lower bound. |
| p. 3 | Lemma 3.1 | `zakSimpleZero` asserts summability and two-sided comparison with the amplitude modulus times distance to (½,½). Both positive constants depend only on γ with Re γ > 0, uniformly over all nonzero complex amplitudes and all points. |
| p. 4 | Lemma 4.1 | `heatBoundary` takes h and h/dist(·,0) in L² as in (3.1). The sums with weights exp(−4π²t‖k‖²) converge absolutely for t > 0 and tend to zero as t ↓ 0. No unweighted summability is assumed. |

The basis indexes samples by ℤ² with v the absolute determinant. The integral conjugates the modulated translate of the normalized Gaussian. Every competitor ranges over complex L²(ℝ). In (1.1), `HasSum` requires the magnitudes at all other indices to sum to the magnitude at one distinguished index.

The half-open unit square carries Lebesgue probability measure. Distance to the center is Euclidean there. Distance to zero wraps each coordinate, and division at zero affects only a null point.

This map describes the statements only. The proofs in `Challenge.lean` are left open for comparison.

- PDF SHA-256 `772de0f7eb6adf86f89b890ee79a891d7a7c645e2bd96ebca5cf53930c424b03`
- `Challenge.lean` SHA-256 `d65fed8c49ba0ac844eab39245661b5486c00e64b7283cdb5348d1b6c3521aca`
