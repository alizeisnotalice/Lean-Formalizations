# R367 · Critical Growth in Orthonormal Strichartz Estimates on the Line

[Hexagon 2612.07573v1](https://hexagonmath.org/2612.07573v1) by Yibo Peng, Haotian Tang and Zhihao Zheng. The declarations in `Challenge.lean` use the namespace `PalomarR367`.

In (1.1), `best` takes all orthonormal families in complex L²(ℝ) and the full complex ℓᵝ coefficient unit ball, equivalent by homogeneity to the least constant. Ordinary frequency gives the multiplier exp(−4π²itξ²). `mixedNorm` takes the spatial essential supremum at each time, then the extended L² norm in time.

| PDF | TeX lines | Declaration | Scope |
| --- | --- | --- | --- |
| Theorem 1.1 and following paragraph, p. 1 | 87–94 | `sharpGrowth` | One pair of positive absolute constants compares the sharp constant for every N ≥ 1 and 3/2 ≤ β ≤ 2 to min(√log(1+N), 1/√(2−β)). At β = 2 only the first term remains. The final sentence of Theorem 1.1 states that the supremum over lengths is comparable to 1/√(2−β) as β ↑ 2. This comparison holds for all b < β < 2 for some b < 2. For 1 ≤ β ≤ 3/2 the finite-length constants are uniformly comparable to 1. |
| Lemma 2.1, p. 2 | 104–109 | `compactKernelEstimate` | The kernel defines a bounded compact operator on spacetime L². The first N squared singular values sum to at most C D² ‖w‖₂² log(1+N) for all N ≥ 1. |
| Corollary 2.2, p. 3 | 155–157 | `schattenEstimate` | The full q-power series converges and its q-th root is at most C D ‖w‖₂ / √(q−2) for all 2 < q ≤ 3. |

Both kernel estimates have absolute constants. In (2.1), W ≥ 0 and the complex kernel are measurable up to null sets. The spatial integral w(t) of W(t,·)² exists a.e. and w ∈ L². The kernel modulus is at most D W(t,x) W(s,y) / √|t−s| a.e., with D ≥ 0. Equal times form a null set.

`represents` requires absolute integrability for every pair of spacetime L² vectors. Their pairings determine the same operator uniquely in both conclusions. Lean puts the test vector first in the inner product. `singular A n` is the distance to operators of rank ≤ n, the approximation characterization of singular value n+1. The challenge does not separately prove the spectral characterization.

The proof arguments in `evolve` use identical explicit standard-library terms in the two independent modules. This preserves the same Fourier evolution and avoids importer-dependent elaboration of auxiliary proof constants.

## Source checksums

- PDF SHA-256 `9cc7f0c4956d4d741f6c460150533f0f1175a815dc085c07b0a48e4c75d66b29`
- TeX SHA-256 `0f72b9b96224c235051dfa1a6804e6e55c8c8e656b2d13ec30bcc341d9fd76c1`
