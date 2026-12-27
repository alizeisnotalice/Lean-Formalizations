# Positive spectral divergence of convex Wigner cutoffs in high dimension

[Hexagon 2612.08059v1](https://hexagonmath.org/2612.08059v1) · [PDF, p. 1](https://hexagonmath.org/pdf/2612.08059v1#page=1) · `PalomarR506.positiveSpectralDivergence`

**Theorem 1.1.** For each integer d ≥ 4, two positive constants and one real threshold R₀ ≥ 1 work for every real R ≥ R₀. Each clause supplies its own compact convex body E with nonempty interior and its own complex Schwartz function f of squared L² norm one. Both require E ⊆ B(0,R) and the signed lower bound c R^(d−7/2), with the corresponding constant.

| Clause | Required inner ball | Additional boundary condition |
|---|---|---|
| First | B(0,R − 10⁻⁴ R⁻³) | None |
| Second | B(0,R − 2·10⁻⁴ R⁻³) | Real analytic with all principal curvatures strictly positive |

The balls are closed as in Section 3. `phaseBall` uses the sum of squared coordinate norms in phase space with product volume. `signedIntegral` takes the real part of the integrated diagonal Wigner distribution, real by Hermitian symmetry. The phase is −2πi y·ξ. The target gives the quadratic-form witness directly. The two volume consequences in §5 are also independently compared.

For the second clause, a local analytic defining function has nonzero differential and E on the nonpositive side. Dividing its tangent Hessian by the positive gradient length gives the outward second fundamental form. Taking the maximum of the two thresholds permits a common R₀.

PDF SHA-256 `affa46c7be2e969f01c6d63828dc29a25104e3d813450999abad7ae5481ed4c8`.

## Section 5 (printed p. 6)

* `PalomarR506.criticalVolumeFamily`: for each integer d≥4 a positive constant and one real threshold R₀≥1 work at every real radius R≥R₀. The actual analytic strictly positively curved body contains the closed ball R−2·10⁻⁴R⁻³, lies in the closed ball R, and its normalized Schwartz witness has signed Wigner integral ≥ c |E|^{(2d−7)/(4d)}. Actual full phase-space product Lebesgue volume, no model-volume substitution.
* `PalomarR506.noVolumeLoss`: for every integer d≥4, every real δ<(2d−7)/(4d), and every M>0, an actual body with real-analytic strictly positively curved boundary and normalized Schwartz witness has signed Wigner integral strictly larger than M|E|^δ. The endpoint δ=0 and negative δ are included. The body has nonempty interior, derived from positive signed integral, zero measure of convex frontier, and compactness.
* Coordinate transport uses an exact Euclidean sum-to-product linear equivalence preserving phase-space measure and signed Wigner pairing. All three declarations are independent Mathlib-only Challenge targets. The original public Lean source has both volume results; no separately assumed spectral theorem.
