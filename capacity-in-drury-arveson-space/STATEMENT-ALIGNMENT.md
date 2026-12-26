# Capacity in Drury–Arveson Space

[Hexagon 2612.07285v3](https://hexagonmath.org/2612.07285v3) by Yibo Peng, Haotian Tang and Zhihao Zheng. The declarations in `Challenge.lean` use the namespace `PTZ.R144`.

The ball is the open unit ball of any separable complex Hilbert space with its relative Borel structure. Lean reverses the inner product arguments to match linearity in the first entry. K is the Drury–Arveson kernel and R its real part.

| PDF | Declaration | Scope |
| --- | --- | --- |
| Theorem 1.1, p. 1 | `theorem_1_1` | For every finite positive Borel measure μ, Bμ ≤ squared embedding norm ≤ 17286 Bμ. Bμ is the supremum of μ(E)/C(E) over nonempty compact E. Both quantities allow infinity. |
| Lemma 2.1, p. 1 | `lemma_2_1` | R is positive definite over complex scalars and R ≥ 1/2. The squared K embedding norm lies between the squared R embedding norm and twice that value. |
| Lemma 2.2, p. 2 | `lemma_2_2` | On each nonempty compact E the minimum energy is attained, 0 < C(E) ≤ 2, and finite-support probabilities approximate the energy of every probability on E. Both kernel norm identities hold for finite complex measures carried by E. |
| Lemma 3.1, p. 3 | `lemma_3_1` | The quasi-triangle bounds for D and Δ have factors 2 and 3 respectively, for all triples. |
| Lemma 3.2, p. 3 | `lemma_3_2` | A finite positive measure carried by compact F with potential U ≤ 1 throughout F gives mass ≤ 81s to every strict box Δ(x,z) < s for s > 0. |
| Proposition 3.3, p. 3 | `proposition_3_3` | Under Lemma 3.2’s hypotheses U ≤ 1440 on the whole ball. |
| Lemma 4.1, p. 4 | `lemma_4_1` | For any minimizing probability scaled by C(E), its mass and the squared R-space norm of U equal C(E). U ≥ 1 on E, U = 1 on the support and U ≤ 1440 everywhere. |
| Proposition 5.1, p. 4 | `proposition_5_1` | For every f in the R-space, finite J ⊂ ℤ and compact Fⱼ contained in the closed levels ‖f‖ ≥ 2ʲ, the sum of 4ʲ C(Fⱼ) over J is at most 2881 times the squared norm of f. |

`normSqLE` tests the evaluation pairing on all finite combinations of kernel sections. The Gram bound makes the pairing well defined even for singular Gram matrices. Completion and Riesz representation identify the test with an RKHS ball, and `normSqIs` takes the least squared radius. The challenge does not separately prove equivalence to a bundled RKHS.

`capacity` uses the reciprocal infimum and assigns zero to the empty set. Probabilities live on the ball and give zero mass to the complement of E. Section integrals are specified pointwise, with membership and the squared norm identity asserted together. A complex measure has finite variation. Conjugating both integrand and result implements integration against its conjugate. A separate Bochner integral construction and the multiplier problem are outside the targets.

## Source checksums

- PDF SHA-256 `897ce58db396c7d20376df43f10401e55657c64097f82e46bbfadb559389e1c1`
- TeX SHA-256 `96ab0f4a60f3dcda7b2f0b220a6723ae95f3effa97f77491b10bd5a2d083feac`
