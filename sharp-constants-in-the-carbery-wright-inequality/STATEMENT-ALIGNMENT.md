# Sharp Constants in the Carbery–Wright Inequality

[Hexagon 2612.07286v3](https://hexagonmath.org/2612.07286v3) · Namespace `PalomarR193`

| Result | Target | Scope |
|---|---|---|
| Theorem 1.1, p. 2 | `theorem_1_1` | For each integer k ≥ 1 and r > 0, the least scalar and uniform Banach constants coincide. For degree ≤ k, Nᵣ > 0 and u > 0, the coefficient of $(u/N_r)^{1/k}$ is $\max(1,2m_r^{1/r})$ for k = 1 and $2^{2-1/k}m_{kr}^{1/(kr)}$ otherwise. |
| Lemma 2.1, p. 3 | `lemma_2_1` | For a sublevel probability p ∈ (0,1), any matching model quantile t gives the Chebyshev envelope bound on strict upper tails at every real threshold. |
| Proposition 4.1, p. 4 | `proposition_4_1` | For every real θ ∈ [0,1] and r > 0, the least upper bound of M(t) for t > 0 and θt < 1 is $\max(1,2^r m_r)$. |

Index n = 0 covers log-concave probabilities in all finite dimensions, including singular laws. Log-concavity is tested on compact sets. The model has θ = 0 and $m_h=\Gamma(h+1)$. For n > 0 the law on the domain is normalized volume on a convex body in dimension n. Its model has θ = 1/n and $m_h=n^h\Gamma(h+1)\Gamma(n+1)/\Gamma(n+h+1)$. Lean evaluates 1/0 as zero in the model parameter.

Polynomials are finite sums of real monomials with vector coefficients. The Banach estimate is uniform over targets, including the zero space. Complex targets can be viewed as real spaces with unchanged norm.

Public PDF SHA-256 — `3ad344a60073b44aed35c74aa71998e303716809fdf844bf32ed26d3ca83e6b8`
