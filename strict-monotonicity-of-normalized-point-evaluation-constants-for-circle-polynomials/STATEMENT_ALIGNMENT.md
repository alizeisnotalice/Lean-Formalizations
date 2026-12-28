# Statement alignment

Source: [original v1 manuscript](https://hexagonmath.org/2612.08533v1). The source document has two numbered theorem environments (main, diskthm, printed Theorems 1.1 and 1.2).

Challenge.lean and Solution.lean have byte-identical independent mathematical definitions; Challenge imports only Mathlib. The moment uses probability Haar arc length on the whole circle. circleEvaluation is the joint supremum of the evaluation ratio over all nonzero complex polynomials of degree at most n and all unit circle points; this is exactly the stated supremum involving the boundary sup norm. pointEvaluation uses the same nonzero-polynomial range at a fixed complex point. No finite coefficient grid, choice of extremizer, comparison inequality, or auxiliary convergence is assumed in either statement.

| Source | Comparator target | Literal scope |
| --- | --- | --- |
| Theorem 1.1 (main) | PalomarR552.theorem_1_1 | Every positive natural degree, strict antitonicity on Ici 1, strictly negative derivative at each real p>1, strict comparisons with 1+np/2 below and above 2, equality at 2, and the degree-one all-positive-exponent counterexample with 0<p<1. |
| Theorem 1.2 (diskthm) | PalomarR552.theorem_1_2 | Every positive natural degree, every real r with 0<r<1, all positive real exponents, the two strict inequalities and exact equality at p=2 for the actual unrestricted polynomial point-evaluation supremum. |

The Solution statements are textually identical to Challenge; Solution proves them via the actual mathematical development. The unnumbered Paley–Wiener application is not included as a separate comparison target here. No claim of external review or all-prose formalization is made.

Pinned Lean 4.38.0-rc2 and Mathlib b388042a3844422c2f0c29bb40a8c3c0595befce.
