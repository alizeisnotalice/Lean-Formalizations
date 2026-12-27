# Branching degrees in the Gilbert–Steiner problem

[Hexagon 2612.08064v1](https://hexagonmath.org/2612.08064v1) · [PDF](https://hexagonmath.org/pdf/2612.08064v1) · `PalomarGilbertSteiner`

For 1/2 < p < 1 set a = 1−p and D = d^(1/(2a)). A flow is a finite simple graph on geometric points with positive masses and one orientation per edge. Pointwise signed boundary coefficients fix the whole atomic measure. Optimality tests every valid competitor with that boundary. The restrictions H ≥ 1 (integer) and R ≥ 1 (real) concern only outgoing masses. Either may be unrestricted, encoded by `none`.

| Source | Target | Scope |
|---|---|---|
| Theorem 1.1, p. 2 | `fixed_exponent` | At each fixed p, B, B₁ and S have order D log d. B₁(H,R)−1 and S(H,R) have order D min{H,1+log R,log d}. Both comparison constants and the eventual dimension threshold precede H and R. |
| Theorem 1.2, p. 2 | `joint_limit` | For every d → ∞ and a → 0⁺, (N^(2a)−1)/(ad) → 1. If ad → c ≥ 0 is finite, log N/d → log(1+c)/(2c), interpreted as 1/2 at zero. The supremum over p is finite for each d ≥ 2 and its logarithm divided by d tends to 1/2. |
| Lemma 2.1, p. 2 | `star_criterion` | The cited star criterion for arbitrary positive lengths and masses with distinct vertices. The free center requires balance and every subset inequality. A source at the center requires just the subset tests. |
| Proposition 2.2, p. 3 | `degree_bound` | Every vertex, d ≥ 1. The bound is L(Cd)^(1/(2a)) with L = 1+⌈log₂(2pd)/a⌉ and C = 2^(2p+1)(2p+1)/(2p−1). For outgoing edges replace L by min{L,H,1+⌈log₂ R⌉}. |
| Lemma 3.1, p. 4 | `axial_gap` | Both deficits Φᵖ−P and Φ^(2p)−P² have positive constants depending only on p, for every M and every fraction vector in [0,1]ᴹ. The coefficient cᵣxᵣᵖ is the difference of consecutive tail powers. |
| Lemma 3.2, p. 4 | `signed_sum` | For each fixed absolute signed-sum constant C₀ and η > 0, the cutoff s₀ and upper bound b₀ > 0 precede all 0 < b ≤ b₀, q ≥ 1 and M. K = 2⌊b q^(1/(2a))/2⌋. Every level satisfies the displayed signed-sum bound with size zero or at least s₀. The resulting weighted sum is at most η(∑ xᵣsᵣ)ᵖ. |
| Corollary 4.1, p. 7 | `cross_polytope` | For d ≥ 4, any unit axis and a transverse orthonormal basis with both signs, unit lengths and unit sink masses. Optimality with degree 2d−1 is equivalent to (d−1)^(2p−1)−1 ≥ (d−2)(2d−2)^(−2a). |
| Lemma 4.2, p. 7 | `empirical_positive_part` | For q → ∞, even n and log n/log q → ∞, sample n/2 independent uniform sphere points and add their antipodes. For each fixed B, ξ > 0, one event of probability tending to one bounds the positive-part mean by its marginal expectation plus ξ for all unit v and all thresholds of magnitude ≤ B. |

`sinkCounts` excludes the incoming edge, so N = B₁(1,1)−1. Corollary 4.1 uses unit lengths. Extending it to other positive lengths with distinct vertices uses the length-independent criterion in Lemma 2.1. The finite maxima in Theorem 1.2 are expressed as attained integer maxima. The unrestricted-mass supremum over p is outside this theorem. Levels start at zero. In Lemma 2.1 the empty sink family gives the empty graph because a zero-flow connection is omitted. This degenerate case does not enter the degree maxima.

PDF SHA-256 `db0c073331b30922b79c134eb1146e326350a01ea801e0329b92c5e0356ab7c9`.
