# Sharp Rescaling Constants for Rank-One Operators

[Hexagon 2612.07580v1](https://hexagonmath.org/2612.07580v1) · [PDF](https://hexagonmath.org/pdf/2612.07580v1) · Namespace `PalomarR369`

- Public PDF SHA-256 `711fff98321595650a47a9eaa91820b9f27073dd4f51f16c1f85c6ca08b96b11`
- Source TeX SHA-256 `147c1651a23eb7c63ee57de607d7ca7d00d29380a0e6834db4231c1b6db1a3a0`

| Paper | Lean target | Scope |
|---|---|---|
| Theorem 1.1, p. 2 | `theorem_1_1` | For each real or complex field, the least constant in B ≤ KC is 1/(√(pq) μ(p) μ(q)) for positive finite dimensions p,q. Over arbitrary Hilbert spaces it is π/2 over ℝ and 4/π over ℂ. Both optima are stated separately for countable families with C finite and for finite tests. |
| Lemma 2.1, p. 2 | `lemma_2_1` | After the finite-dimensional reduction in §2, both spaces are nontrivial and each term has nonzero coefficient and vectors. The maximum of ∑ᵢ ‖mᵢ‖√(uᵢvᵢ) over the two convex hulls of squared coordinate tests exists and equals B. |
| Proposition 4.1, p. 4 | `proposition_4_1` | For every finite complex family, the cb norm equals B. The pairing tests all positive matrix sizes, contractions for each term and amplified unit vectors in both spaces. |

`RCLike` distinguishes the real case by a vanishing imaginary unit. Lean reverses the paper's inner-product arguments. The factor constraint is αᵢ conj(βᵢ) = mᵢ. The mean absolute first coordinates μ use the Gaussian radius formulas of §3. The main theorem allows zero terms and takes an infimum of common upper Bessel bounds without assuming attainment. Section 5's unnumbered series and frame consequences have no separate targets.
