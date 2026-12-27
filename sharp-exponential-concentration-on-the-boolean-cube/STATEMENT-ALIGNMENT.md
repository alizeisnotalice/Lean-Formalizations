# Sharp Exponential Concentration on the Boolean Cube

Yibo Peng, Haotian Tang and Zhihao Zheng, [Hexagon 2612.07288v2](https://hexagonmath.org/2612.07288v2). The preprint states its main result without a theorem number. The declarations use the namespace `PTZ.R274`.

The cube is uniform, the Walsh coefficients can be complex, and all logarithms are natural. The ratio defining N uses the mean of |f|. The right side of (PS) uses the counting sum of |f|. D(n,j) includes the binomial coefficients from 0 through j.

| Location | Declaration | Correspondence |
| --- | --- | --- |
| (PS), p. 1 | `polyanskiy_samorodnitsky` | For each fixed δ ∈ [0,1], the same o(n) error works for all complex inputs of degree at most δn. |
| (1), p. 1 | `finite_estimate` | D(n,⌊d/2⌋) ≤ N ≤ (n+2)¹⁷ D(n,⌈d/2⌉) for 0 ≤ d ≤ n. |
| Abstract and §6, pp. 1, 5 | `uniform_entropy` | For n ≥ 1, one constant bounds the absolute error in log N relative to nH(d/(2n)) by C log(n+2), uniformly over 0 ≤ d ≤ n. |
| Following (1), p. 1 | `entropy_limit` | For a sequence of admissible degrees with dₙ/n → δ ∈ [0,1], (log N)/n → H(δ/2). The relative degrees use positive indices. |
| §2 and (2), pp. 1–2 | `grid_minimizer` | The reduction expresses N as 2ⁿ divided by the minimum counting-weighted cost over real P with P(0) = 1 and degree at most d. Formula (2) gives the chosen minimizer as a product over d distinct roots in 1,…,n. |
| §3 and (3), p. 2 | `split_product`, `outside_ratio` | P = P₁P₂. Outside the roots on the grid with n ≥ 1, the modulus of P₁/P₂ is at most n⁴ and P₁² ≤ n⁴ abs(P). |
| (4), p. 3 | `weight_comparison` | wₖ ≤ Wₖ = (n+1)wₖ/(n+1−k) ≤ (n+1)wₖ for 0 ≤ k ≤ n. |
| (5)–(6), p. 3 | `distance_ratio`, `log_convexity` | The two odd-distance bounds and the explicit strict lower factor use h = n+1−k. The index k lies inside the step-two sequence of P₂ roots of a maximal run. |
| (7), p. 4 | `nearby_transfer` | In a maximal run [a,b], compare the first P₂ root with q = a−1, or the last P₂ root with q = b+1 when b < n. The cost is (n+2)¹⁰. |
| (8), p. 4 | `distance_product` | With q preceding the terminal run, 0 ≤ q < n and L = n−q. The squared product over odd j below q is at most q+1 times the full product, which gives (q+1)w_q including q = 0. |
| After (8), p. 4 | `terminal_transfer`, `block_transfer` | At the last P₂ root of a terminal run the cost against its preceding nonroot is (n+2)³. Every P₂ root admits a nonroot comparison with cost (n+2)¹⁰. A nonroot can be reused. |
| (9), p. 5 | `signed_to_square` | The chain retains the factor 1+n(n+2)¹⁰ and the powers 12, 5 and 17 of n+2. |
| §6, lower bound, p. 5 | `kernel_square` | For m = ⌊d/2⌋ and f = K², deg f ≤ 2m ≤ d and the mean of abs(f) is D(n,m). The modulus of K is at most D(n,m) with equality at zero, so f has peak D(n,m)² there. |

The index of r₁ in `Fin d` is zero. Even zero-based indices therefore form P₁. The predicate `Interior` places k−2, k and k+2 among the P₂ roots and requires all five intervening grid positions, including both ends, to be roots of P.
