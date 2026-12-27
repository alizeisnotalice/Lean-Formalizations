# Divergent logarithmic corrections and two-generator ideals in H-infinity

[Hexagon 2612.07746v1](https://hexagonmath.org/2612.07746v1) · [PDF](https://hexagonmath.org/pdf/2612.07746v1) · Namespace `PTZ.R427`

- Public PDF SHA-256 `efbce25bec328b485aee69f04924403075793dbc00c7a9296bdf1771f09aea68`
- Source TeX SHA-256 `e35b52121db590e36ef68b4038b2858849d85a0a9f3c19755af95389e07d7115`

Profiles ψ are bounded, nonnegative and nonincreasing on [0,∞). Write Φ(s) = s²ψ(log(s⁻²)) for 0 < s ≤ 1 and Φ(0) = 0. Analyticity and identities are restricted to the open unit disc unless stated otherwise.

| Paper | Lean target | Scope |
|---|---|---|
| Theorem 1.1, p. 1 | `theorem_1_1` | For each ψ of divergent integral, one bounded analytic triple has row norm at most one, no common generator zero and target modulus at most Φ of the row norm. No bounded analytic pair solves the equation. |
| Lemma 3.1, p. 3 | `lemma_3_1` | L = 100, odd N ≥ 3 and integer R ≥ 100 satisfying (2.2). On the closed disc the target modulus is at most ¼ Φ of half the normalized row norm. The separation bound forces the last sample positive, so divergence is unnecessary here. |
| Theorem 6.1, p. 7 | `theorem_6_1` | For contractive analytic rows with radial norm on any separable complex Hilbert space, every power q ≥ 2 permits solution bound 20. For each 0 < q < 2 every proposed positive uniform bound fails in dimension two. |
| Theorem 7.1, p. 10 | `theorem_7_1` | For fixed p ≥ 2 and every m ≥ 1, the sharp order under ττ* ≤ (FF*)^p is m^(1/(2(p−1))), with constants depending only on p. The lower bound uses scalar input and two monomials per row. Identical radial profiles allow bound 20 for arbitrary output multiplicity. |
| Proposition 7.2, p. 11 | `proposition_7_2` | Every strictly positive profile, even integrable, admits countably many normalized two-monomial blocks and a bounded analytic column satisfying ττ* ≤ [Aψ(log A⁻¹)]² for diagonal A = FF*, with no analytic Hilbert-valued H² solution. |

The template divides each parity polynomial by its value at one and by √2. The target uses the even sum in (3.1) scaled by 10^(−4), cancelling z before evaluation at zero. The block equations use Hilbert direct sums. Testing every output vector retains the full quadratic-form order, including cross terms. The integrable-profile obstruction concerns infinite independent outputs.

## Source checksums

- Original TeX SHA-256 `e35b52121db590e36ef68b4038b2858849d85a0a9f3c19755af95389e07d7115`.
- The precise accepted underlying PTZ-Lean source commit is `6bc15593dfdf9baf5500d24d0b6151af8a45807f`.
- The complete migrated Lean source map records each original and prior candidate hash.
