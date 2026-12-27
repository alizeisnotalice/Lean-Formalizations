# Endpoint Bounds for Regular Polygon Multipliers

[Hexagon 2612.07290v2](https://hexagonmath.org/2612.07290v2) · Namespace `PalomarR210`

| PDF | Result | Lean target and scope |
| --- | --- | --- |
| p. 1 | Theorem 1.1 | `polygonEndpoints` fixes absolute c, C > 0. For every N ≥ 3 and rotation, the L⁴ and L^(4/3) norms coincide and lie between c log(2+N) and C log(2+N). |
| p. 1 | Lemma 2.1 | `localizedMaximal` fixes real even smooth compactly supported β, γ. One constant depending only on these cutoffs works for both B and HB, all common widths a, b > 0 and every M ≥ 1. The translated L² maximum costs $(1+\lvert u\rvert+\lvert v\rvert)\log(2+M)$ for all real u, v. The positive convolution maximum costs log(2+M). |
| p. 2 | Proposition 3.1 | `halfSpaceSquare` fixes nonnegative C₀, C₁. The L⁴(ℓ²) bound costs log(2+M), uniformly over positive common widths, angles, centers, smooth admissible symbols and inputs. |

The polygon is the convex hull of N equally spaced unit vectors. Each bounded complex-linear operator agrees on Schwartz data with the multiplier using inverse phase +2πi x·ξ. `IsLeast` specifies the exact norm.

Widths a, b denote λ, μ along the tangent and normal. Translation evaluates at x−(u/a)tⱼ−(v/b)nⱼ. The Hilbert factor is −i sgn(nⱼ·ξ). The kernel majorant is C₁Pⱼ with decay exponent −6. The supporting rectangle has half-widths C₀a, C₀b. The cut retains (ξ−cⱼ)·nⱼ ≤ 0. Reordering all indices together preserves maxima and square functions. The Boolean in Lemma 2.1 selects one operator family at a time. A mixed maximum is bounded by the sum of the two maxima.

This map describes the statements only. The proofs in `Challenge.lean` are left open for comparison.

- PDF SHA-256 `6149df46c89b0fa94ebf105393678a762f61c7e381bddc4e77bd19356397c9b4`
- `Challenge.lean` SHA-256 `1cb3747ef52ac8557a1769b7d5b19f92709016de22b04f11f043a6335b681dc4`
