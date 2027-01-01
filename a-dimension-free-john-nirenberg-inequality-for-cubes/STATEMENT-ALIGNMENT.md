# Statement alignment for Q19

*A three-level proof of the dimension-free John–Nirenberg inequality for cubes*, Yibo Peng, Haotian Tang and Zhihao Zheng, [Hexagon 2612.05986v2](https://hexagonmath.org/2612.05986v2) · [PDF](https://hexagonmath.org/pdf/2612.05986v2).

The fifteen targets use namespace `Q19`. Pages refer to the public PDF. Line numbers refer to the text extraction identified below, counted from the first page marker.

| Source | Lean target | Hypotheses and conclusion |
| --- | --- | --- |
| Theorem 1.1, p. 1, lines 15–32 | `theorem_1_1` | Every integer d ≥ 1, positive-side axis-parallel Q, real integrable f with finite positive B_Q(f), and λ > 0. The relative volume of the strict tail is at most 2 exp(−(log 2)λ/(2²⁰ B_Q(f))). |
| Proposition 2.1, p. 3, lines 110–129 | `proposition_2_1` | In the normalization of p. 2, s ≥ S₂₁ and each distinct dyadic parent satisfies f_U ≤ t₂₁. The sum of selected volumes is bounded by 2^(−3/8) times the three level-set volumes with coefficients 3/4, 3/16, 1/16. Parents may overlap. |
| Proposition 3.1, p. 5, lines 214–244 | `proposition_3_1` | For a ≤ b, including a = 0, and d 3^(−n) ≤ 2^(−10) 2^(−d), the retained means with weights 1/2, 1/4, 1/4 sum to at least ((1−2^(−5))/3)a. |
| Proposition 3.2, p. 5, lines 246–289 | `proposition_3_2` | For every selection and finite n, (3.5) holds at each of the three thresholds. The weighted sum of the explicit errors is strictly below 2^(−8). |
| Proposition 3.3, p. 5, lines 290–298 | `proposition_3_3` | Every finite set of distinct dyadic parents, arbitrary child unions and one common finite n. The integral of the squared sum of centered tests is bounded by (7+√2) times the sum of volume times energy. |
| Lemma 3.4, p. 5, lines 302–311 | `lemma_3_4` | With the selections of Section 2 and the fixed horizon (3.2), the test integral over B_m divided by the parent volume is at least the mean retained test minus (3k/(2L))(a/b), for each m. |
| Remark 3.5, p. 6, lines 372–374 | `remark_3_5` | A positive common upper bound on the countable family of dyadic cubes and their ternary descendants suffices as the denominator in (1.1). No supremum over other subcubes is assumed here. |
| Lemma 4.1, p. 6, lines 375–388 | `lemma_4_1` | Any nonnegative function of finitely many signs, σ ≥ 0, 1/4 ≤ s ≤ t ≤ 1, and 1 < q ≤ 3/2. The clipped q-norm at s is at most the clipped p-norm at t with p = 1 + (s/t)(q−1). |
| Lemma 4.2, p. 7, lines 458–466 | `lemma_4_2` | Every Boolean function of mean x has moment of order 13/9 at revelation probability 1/4 at most x^(13/10)(1−ε+ε√x), with ε = 2^(−9/2). |
| Lemma 5.1, p. 9, lines 590–604 | `lemma_5_1` | All of 0 < A ≤ 7/8, 0 < t ≤ A²/2¹⁵, σ ≤ A²/(3·2¹¹), and βt ≤ x ≤ 1. The factor 1+2^(−10) multiplies both shifted tangent terms of (5.4). |
| Lemma 5.2, p. 10, lines 629–638 | `lemma_5_2` | Under the Section 5 assumption 0 < a ≤ b, every N ≥ 1 and m in {19,20,21} satisfy F_N(δ_m) ≤ 2^(−2−(3+17(m−20))/128). |
| Lemma 6.1, p. 11, lines 711–716 | `lemma_6_1` | For x,y,c ≥ 0 with x+y+c = 3 and x+y ≥ 2, both the entropy bound and the squared exponential-difference bound hold for every v > 0. |
| Lemma 6.2, p. 12, lines 745–755 and 775–779 | `lemma_6_2` | For 0 ≤ z ≤ b(1−b), v = ρz, (6.4) uses L(0) = 0 and the formula (6.2) elsewhere. D₀ multiplies the entire bracket. |
| Lemma 7.1, p. 13, lines 839–851 | `lemma_7_1` | The paper states the inequality for a finite family of square-integrable real functions on one finite-coordinate product, weights ξ_ji ≥ 1, and a reciprocal sum at most K for each coordinate. The variance of the sum is bounded by K times the sum of the weighted variances. The Lean target extends this result to an arbitrary coordinate index type with extended nonnegative variances and sums; the finite-product setting is included. |
| Lemma 7.2, p. 14, lines 885–917 | `lemma_7_2` | For a center with its current weight, both (7.3) and (7.4) apply to each interior cut. An exterior cut, including an endpoint, stays outside the open interval in both children. |

## Modeling conventions

* Cubes use lower corners and positive side lengths. Closed faces overlap on null sets. `Seminorm` uses a real least upper bound over all positive-side subcubes including Q. Sections 2–3 normalize to the unit cube, average zero and seminorm one. A common grid depth is used in every coordinate, starting at zero. The countable family in Remark 3.5 includes each dyadic parent itself.
* L = 2¹², δₘ = 2⁻ᵐ, Hₘ = 1/(2δₘ)+3L, Sₘ = Hₘ+L and tₘ = s−Sₘ. Level sets use f > tₘ+L. Only children of mean > s−L enter the packing selection. Other selections are arbitrary Boolean functions.
* The central interval of length 3⁻ʲ in each rescaled coordinate encodes a hidden sign. Visible signs stay fixed. A common point indexes all times. Equally weighted completions give the conditional mean. Each hidden sign is revealed independently with probability s, equally split between signs, with s = 2/3 for one ternary step. The potential min(x,b)−bx uses b = 2^(−11/2). Loss is its one-step conditional decrease. Retention includes equality at δₘ.
* k = 3/(1−b), ρ = k/b, D₀ = k/4 and η = 5/128. The tests apply 1−exp(−ρH) to full and retained losses. Slices overwrite coordinate i, hidden before j and fixed thereafter. Their full mean thus averages the other coordinates. J sums over 1 ≤ j ≤ n. Energy uses the uncentered second moment plus ηJ. The right side of (3.5) is twice the retained test mean minus D₀/b times the retained loss mean plus eₘa/b, with eₘ = k²δₘ/b times (2+3η log(b/δₘ²)).
* In Section 5, σ = 2⁻¹⁷ and β = 2^(1/5). The crossing sum uses aⱼ ≤ t and the positive part of aⱼ₊₁−σ over 0 ≤ j < N, divided by a. The exponent in (5.7) uses real subtraction at m = 19. Logarithms are natural and 0 log 0 = 0.
* For Lemma 7.1 the paper assumes a finite-coordinate product. The selected Lean theorem extends the inequality to arbitrary product probability spaces and extended nonnegative variances and sums. Overwriting xᵢ in the inner variance makes the full average equal to the one over remaining coordinates. With no coordinates all variances vanish. Lemma 7.2 allows ξ ≥ 1, with ξ = 1 when −8 < c < 9. Far centers may have any weight ≥ 1. For each child e the center becomes 2c−e and its weight resets to one if near, otherwise multiplying by √2.

## Sources

- PDF SHA-256 `388936a1b25fe5ec6111ca46ede513d9fc179274921958d3c799604fe0147864`
- Text SHA-256 `b6d640386a4972cf0c13bdf068448c73290a53a4a88359a918114fe9f31e90e0`
