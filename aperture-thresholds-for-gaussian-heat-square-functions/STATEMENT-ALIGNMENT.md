# Aperture Thresholds for Gaussian Heat Square Functions

[Hexagon 2612.07293v2](https://hexagonmath.org/2612.07293v2) by Yibo Peng, Haotian Tang and Zhihao Zheng. The declarations in `Challenge.lean` use the namespace `PTZ.R245`.

Equation (1), p. 1, uses Lebesgue measure in every integer dimension d ≥ 1 and aperture λ ≥ 0. The heat kernel has covariance 2tI and P₀ is the identity. `Q` averages the sum of squared moduli of the spatial derivatives of Pₜf at heat time λt. `square` integrates Q over t > 0 before taking the square root. `operatorNorm` takes the supremum of the norm ratio over all nonzero complex Lᵖ inputs and allows infinity.

## Theorem 2.1

For 1 < p < 2 put λ∗ = (p−1)/(2−p), q = p/2 and η = p[(p−1)−λ(2−p)].

| PDF | Declaration | Scope |
| --- | --- | --- |
| (2), p. 1 | `theorem_2_1_threshold` | At fixed p and λ, the supremum over d is finite exactly when λ < λ∗. |
| pp. 1–2 | `theorem_2_1_explicit` | For λ < λ∗, every 1 + λ/(1+λ) < p₀ < p and r = p/p₀, the bound on every Lᵖ input is (r/(r−1))^((1−q)/p₀) η^(−1/2) times the input norm. |
| pp. 1, 4 | `gaussian_test` | For every p > 1, exp(−‖x‖²/2) has finite positive Lᵖ norm and its ratio is at most the operator norm. |
| pp. 1, 4 | `theorem_2_1_critical`, `theorem_2_1_supercritical` | For all sufficiently large d the Gaussian ratio is at least cₚ d^(1/4) at λ∗ and c exp(c′d) for λ > λ∗. The positive exponential constants depend only on p and λ. Both comparisons with the operator norm are included. |
| pp. 1, 4–5 | `theorem_2_1_uniform`, `theorem_2_1_two` | For each finite p ≥ 2 the bound is joint in d and λ. At p = 2 the norm is 1/√2 and every squared output norm equals half the squared input norm. |

## Supporting formulas

Equations (3)–(6) use Schwartz inputs. The main upper bounds cover all Lᵖ inputs.

| PDF | Declaration | Scope |
| --- | --- | --- |
| (3), p. 2 | `gaussian_comparison` | At each x and t > 0, if 1 < p₀ ≤ 2 and λ/(1+λ) ≤ p₀−1, then $F \le (P_{(1+\lambda)t}\lvert f\rvert^{p_0})^{2/p_0}$. |
| (4), p. 3 | `energy_identity` | For $F = P_{\lambda t}\lvert P_t f\rvert^2$, ((1+λ)Δ−∂ₜ)F = 2Q and ‖∇F‖² ≤ 4FQ. |
| (5), p. 3 | `regularized_energy` | The exact chain rule for (F+ε)^q − ε^q and lower bound η(F+ε)^(q−1)Q hold for every ε > 0 and 1 < p < 2 at every aperture. |
| (6), p. 3 | `integrated_energy` | For λ < λ∗ the spacetime integral of F^(q−1)Q is bounded by η⁻¹ ‖f‖ₚ^p. The integrand is zero at F = Q = 0 and infinite at F = 0 < Q. |
| (7), p. 4 | `gaussian_formula` | The exact Gaussian ratio Q(x,t)/‖f_d(x)‖² uses u = 1+2t, v = 1+(2+4λ)t and R = ‖x‖² for all x and t > 0. |

## Source checksums

- PDF SHA-256 `0358bc4a16412e49fb8bebebfaedd0613ac4ef98fc43b68d391cecc0fdbff8de`
- TeX SHA-256 `1acea8a87212ff6cae3d3375fb7c9f94c9c08bfb6903a1dc83d1fbaaab178bd3`
