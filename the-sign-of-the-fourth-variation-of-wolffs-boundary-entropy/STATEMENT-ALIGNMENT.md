# Q25 · Statement alignment

Yibo Peng, Haotian Tang and Zhihao Zheng, *The sign of the fourth variation of Wolff’s boundary entropy*, [Hexagon 2612.02080v1](https://hexagonmath.org/2612.02080v1) ([version link embedded in the PDF](https://hexagonmath.org/abs/2612.02080v1)). Page numbers refer to the four-page v1 PDF.

| Source | Lean declaration | Statement |
| --- | --- | --- |
| Theorem 1, p. 1, proof on p. 3 | `PalomarQ25.negative_fourth_variation` | For each horizontal dimension $m\ge 2$, some nonzero odd real $f\in C_c^\infty(\mathbb R^m)$ satisfies $C(f)=0$ and $Q(f)<0$. The statement includes absolute integrability of the cubic density as specified on p. 4. |
| Theorem 2, p. 1, proof on p. 4 | `PalomarQ25.positive_quadratic_feedback` | For every $m\ge2$ and every nonzero real test function $f$, each radial test function $\phi$ equal to $\lVert x\rVert^2/2$ on the closed unit ball gives $L_f(R^2\phi(\cdot/R))\to12(m-1)\int f\Lambda f$ as $R\to+\infty$. The limit is strictly positive, and some test function $\theta$ satisfies $L_f(\theta)>0$. |

## Conventions

The ambient dimension is $n=m+1$. Every spatial integral uses Lebesgue measure on the Euclidean space of dimension $m$. The real test functions are smooth and compactly supported. The gradient and Laplacian act in the horizontal variables.

With $s=(m+1)/2$, the Poisson kernel at positive height is
$$
\frac{\Gamma(s)}{\pi^s}\frac{t}{(\lVert x-y\rVert^2+t^2)^s}.
$$
The extension takes the value $f(x)$ at zero. The derivative within $[0,\infty)$ gives $U$ from p. 1. The choice of extension at negative heights has no effect. As on p. 2, $\Lambda=-U=(-\Delta)^{1/2}$.

The cubic integral uses (1). Its explicit integrability clause rules out a zero from Lean's convention for nonintegrable functions. The quartic uses the full fourth derivative density on p. 2 immediately before (4), divided after integration by 24. The functional $L_f$ uses (3), so the fourth derivative for a perturbed graph in (2) is $24Q(f)-L_f(\theta)$.

In Theorem 2, radiality means constancy on spheres. The real filter at positive infinity eventually has $R>0$. Only the convergence clause depends on $\phi$. Positivity and the final existence assertion apply to every nonzero $f$ without a chosen cutoff or a condition on $C(f)$.

## Scope and dependencies

The starting point follows the formalization paragraph on p. 4. Lewis, Verchota and Vogel, [*Wolff snowflakes*](https://doi.org/10.2140/pjm.2005.218.139), §§3 and 6, supply the identification of the integral expressions with derivatives of the Green-function boundary entropy. Pages 1–2 cite their (3–10), (3–12), (3–14), (6–4), (3–5), (3–6) and (3–20). The challenge defines the integrals directly and leaves the shape-derivative identification outside its scope.

The conjectures from reference [1], Wolff's dimension criterion, the approximation discussion on p. 1 and the unnumbered planar remark on p. 3 are outside the two numbered theorems. Equations (1)–(12) carry formula numbers. The convergence rate on p. 4 appears in the proof only.

The independent Challenge intentionally leaves its two comparison theorems open. The fixed prior formalization independently replayed the two integral statements with the actual one-sided Poisson trace; the distinct migration must also pass the clean build and Comparator checks. No human or registry review is claimed.
