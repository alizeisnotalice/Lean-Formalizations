# Additive Energy on Varieties Without Real Lines

[Hexagon 2612.07284v3](https://hexagonmath.org/2612.07284v3) · Namespace `PalomarR163`

| Result | Target | Scope |
|---|---|---|
| Theorem 1.1, p. 2 | `theorem_1_1` | Every finite nonempty A on the real locus of a complex affine algebraic set of dimension ≤ k and total degree ≤ B, with no real affine line. For each ε > 0, C,L precede B in $C B^L N^{a_k+\epsilon}$. For k ≥ 3 they may depend on B in $C N^{a_k}\log^L(2+N)$. |
| Lemma 2.1, p. 2 | `lemma_2_1` | In the irreducible setting of §2, with a real point and actual dimension k > 0, every nonzero real translation gives intersection dimension ≤ k−1 and total degree ≤ B². |
| Lemma 3.1, p. 4 | `lemma_3_1` | Fourth-root subadditivity for any two finite subsets of real affine space, including overlapping or empty sets. |
| Proposition 3.2, p. 5 | `proposition_3_2` | For integer D ≥ 4B and $K=C_n B^n D^{k-1}$, the bound is $E(Y)\le (1+K)N^2+K^2\sum_i E(A_i)$, with N the size of all of A. Each occupied connected component contributes once. |

Energy counts ordered quadruples. The exponent is 2 for k = 0,1 and 3−2/k otherwise. Dimension counts strict inclusions of irreducible closed subsets. Total degree sums over all maximal irreducible components, including lower-dimensional ones. Each component uses the largest finite cardinality of a complementary complex affine linear section. Equivalence to projective degree is not a separate target.

In Proposition 3.2 the real projection extends to a complex linear map taking V onto the target with at most B points per fiber. The partition polynomial has degree ≤ D. The projected occupancy constant `Cpart` and the coefficient `C` in K are chosen before k, B, D, the variety, the finite set, the projection and the polynomial. Both depend only on n. Section 3 applies polynomial partitioning [GK] to the distinct projected points (source lines 148–157). The first conjunct records that a partition exists with `Cpart`. Proposition 3.2 (lines 193–196) gives the energy estimate for each partition with that same occupancy constant. The coefficient on the lifted cell sizes in the paper is B times the projected occupancy constant. No crossing estimate is assumed.

Public PDF SHA-256 — `5a07bdb666bd6c56c21139a3a5daf77723f0a2a7586be7d9a31ae095ef9650c6`
