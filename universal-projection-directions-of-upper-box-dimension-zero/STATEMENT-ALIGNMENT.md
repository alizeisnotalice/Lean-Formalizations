# R339 statement alignment

Yibo Peng, Haotian Tang, and Zhihao Zheng, *Universal Projection Directions of Upper Box Dimension Zero*, Hexagon 2612.07287v2, pp. 1–5. Page numbers refer to the printed pages of this version. The two numbered results appear in namespace `PalomarR339`.

## Page 1, Theorem 1.1 — `universal_projection_directions`

- The dimensions are arbitrary natural numbers with \(1\le k<d\). The existential quantifier on the nonatomic probability \(\nu\) precedes both source quantifiers. Each almost-everywhere assertion is inside its own source quantifier, allowing the exceptional directions to depend on that source.
- `Space d` is real Euclidean space. `Grassmann d k` represents each \(k\)-plane by its orthogonal projector, with distance \(\|P_V-P_W\|_{\rm op}\) and the induced Borel structure. The image of a set and the pushforward of a measure are taken in the ambient space. The isometric inclusion of the closed subspace preserves Hausdorff dimensions and Borel sets.
- Compactness of the support is explicit in the abstract on p. 1. For each \(\varepsilon>0\), `upperBoxZero` requires covers by at most \(r^{-\varepsilon}\) open balls at every sufficiently small positive radius. This is equivalent to zero upper box dimension on nonempty compact sets by the limsup definition. Centers may lie anywhere in the Grassmannian.
- For each analytic set, including the empty set, the projected Hausdorff dimension equals \(\min(k,\dim_H E)\). For each finite nonzero positive Borel measure the projected lower Hausdorff dimension equals \(\min(k,d_*(\sigma))\). The definition `lowerHausdorffDim` uses the infimum over **all** positive-mass Borel sets, as specified immediately before the theorem. Lean's measures are positive by construction.

## Page 2, Lemma 3.1 — `finite_branching_estimate`

- Section 2, pp. 1–2, gives \(D=k(d-k)\) and the definition of a singular scale. The lemma uses only the positive integer \(D\). Every such integer occurs by choosing \(k=1\) and \(d=D+1\).
- Section 3, p. 2, fixes \(b=2^B\ge32\sqrt D\), which implies \(B>0\). In `digitLaw` the samples are independent over level and coordinate, taking values \(0,b-1\) with equal probability. Index \(n\) of the infinite set \(A\) refers to digit \(n+1\). The expansion `digitPoint` replaces inactive digits by zero. The hypothesis `blocksMeet A M (j / B)` tests every consecutive length-\(M\) block among the first \(\lfloor j/B\rfloor\) levels, with \(M\) a positive integer.
- The constants in `K`, `H`, `c`, `beta`, and `prefactor` are
  \[
  L=2^D,\quad K=M(B+1),\quad
  H=B(M+3)+\lceil\log_2(2\sqrt D)\rceil+3,\quad c=-\log_2(1-1/L),
  \]
  \[
  \beta_M=\min\{b^{-M}/(32\sqrt D),c/K,1/2\},\qquad C_M=2^{\beta_M H}.
  \]
  The expression for \(L\) is substituted directly in `c`.
- For each point of the Borel subset \(\Theta\) of the support, `singularScales` requires at least \(\ell\) distinct dyadic radii \(2^{-i}\) with \(0\le i\le j\), including both endpoints of the scale range. The radii and hyperplanes may vary with the point. The test concerns \(\Theta\) itself. The conclusion is exactly \(\mu(\Theta)\le C_M 2^{-\beta_M\ell}\), with the nonnegative real bound embedded in the extended nonnegative reals.
- **Boundary convention.** Section 2 allows all affine hyperplanes and does not specify the boundary of the neighborhood. The challenge uses an open ball and the closed strip \(|\langle u,x\rangle-t|\le\beta_M r\) for a unit normal. This includes singularities witnessed by open strips as well. The dyadic interpretation of “scales” follows the spread condition on p. 2.

The unnumbered projection input attributed to reference [1] on p. 2 is background. Neither target assumes that input as a hypothesis. This alignment records statement choices only. No human review is asserted.
