# Endpoint Sobolev Regularity of the Uncentered Hardy–Littlewood Maximal Operator

[Hexagon 2612.07139v2](https://hexagonmath.org/2612.07139v2) · Namespace `PTZ.R132`

The seven targets cover all three theorems, three lemmas and one proposition. The applications in §8 invoke Theorem 2.1 and have no separate numbers.

| Result | Target | Scope |
|---|---|---|
| Theorem 1.1, p. 1 | `theorem_1_1` | For d ≥ 2 and 0 < a ≤ A, one C(d,a,A) controls the $W^{1,1}$ gradient and BV variation bounds for every α ∈ [a,A]. Boundary centers are allowed. |
| Theorem 1.2, p. 1 | `theorem_1_2` | Joint convergence for $W^{1,1}$ inputs and positive apertures, in $L^{d/(d-1)}$ for values and L¹ for gradients. |
| Theorem 2.1, p. 3 | `theorem_2_1` | One C(d,B,ρ₀,δ) works for every admissible family, nonempty positive interval and signed BV input. It controls the critical norm, total and singular variation, and variation on Q by that on 3Q when every radius is ≤ ℓ(Q)/4. |
| Lemma 3.1, p. 4 | `lemma_3_1` | Finite family, real smooth compactly supported input, nonempty compact J ⊆ [s,2s]. The cone cutoff is $\eta_d$. The bound is $C(d,\rho_0,\delta) B D_n$ for finite lists of signed measures. |
| Lemma 4.1, p. 6 | `lemma_4_1` | Fix a finite sphere net once per dimension. A single $C_d$ gives all three estimates for every compactly supported finite vector measure, N ≥ 1, admissible choice of moment directions and initial net point. The transition entries are Lipschitz in space. |
| Proposition 5.1, p. 7 | `proposition_5_1` | For smooth compactly supported data, the gradient bound for the finite maximum is uniform in 0 < r₀ ≤ 1 and the family size. N is the first positive level with 2⁻ᴺ ≤ r₀. |
| Lemma 5.2, p. 8 | `lemma_5_2` | The scalar cancellation of §5 uses the net of §4. Its total variation bound has a dimensional constant. With the mollifier fixed before the local constant, the same pieces give the estimate on every half-open cell. The diameter includes G, H and the upper endpoint W from level k through N. |

In §2 the body has a unique inward normal at every boundary point and satisfies (2.1) with a common segment length. The probability density is chosen independently of the body. The BV input is integrable. Outputs are locally integrable and finite a.e. Scalar test functions specify distributional derivatives. Testing on every Borel null set compares singular variations. In §3, the residual measure is nonnegative on the open cube of side 21s. Only errors with h < 1 require zero mass and support diameter ≤ 2√d s h.

In §4, `fixedNet d` chooses one finite 1/640-net on the unit sphere by compactness. Its size depends only on d. The first sum uses ordinary suprema of marginals. The second uses $2^{j-k}$ times the essential supremum of $U_j$ on the closed neighborhood $Y_q$.

In §5, the direction set contains the coordinate vectors and all tests from this same net. At level N the input is the scalar derivative localized by the hat. At each earlier level it is the weighted sum of the next remainders. The cancellation removes all of the smaller Jordan part and the same mass proportionally from the larger part. The remainder has one sign. The decomposition identity, support and mass conditions, total variation estimate and local estimate use the same pieces. The charge uses weights $2^{(k-l)/2}$.

Public PDF SHA-256 — `023bd1a3b54eba7600c4886f8d248a3aec80379bf7c38bcc8acf8b9d82ca75f1`
