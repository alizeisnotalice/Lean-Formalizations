module

public import Gap.Recovery.PositiveTraceLength
public import Gap.Recovery.RoundStressProduct

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry Heat Selection InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem round_opNorm_sq_le_hsSq (T : End n) : ‖T‖ ^ 2 ≤ hsSq T := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hNorm (v : Amb n) : ‖v‖ ^ 2 = ∑ i, ⟪b i, v⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right v).symm
  have hHS : hsSq T = ∑ i, ‖T.adjoint (b i)‖ ^ 2 := by
    rw [← tensorNormSquared_eq_hsSq]
    unfold Hodge.tensorNormSquared
    simp_rw [hNorm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change ⟪b i, T (b j)⟫_ℝ ^ 2 = ⟪b j, T.adjoint (b i)⟫_ℝ ^ 2
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hSS : 0 ≤ hsSq T := sq_nonneg _
  have hOp : ‖T‖ ≤ Real.sqrt (hsSq T) := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [hNorm (T v), mul_pow, Real.sq_sqrt hSS, hHS, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [← ContinuousLinearMap.adjoint_inner_left T v (b i), ← sq_abs (⟪T.adjoint (b i), v⟫_ℝ),
      ← mul_pow]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (abs_real_inner_le_norm _ _)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hOp).trans_eq (Real.sq_sqrt hSS)

theorem actual_round_positive_trace_tangentVector (hn : 0 < n)
    (f : Lp ℝ 2 (round n)) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hYTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    {M l B : ℝ} (hM : 0 ≤ M) (hl : 0 < l) (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, 0 ≤ f y ∧ f y ≤ M)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t f x) ≤ B) :
    (∫ x, f x * ‖Y x‖ ^ 2 ∂round n) ≤ B / (1 - Real.exp (-1)) *
      ∫ x, l⁻¹ * ‖Y x‖ ^ 2 + hsSq (covD Y x) ∂round n := by
  have hMetric (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
      ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, covD Y x v⟫_ℝ := by
    change ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, proj x (fderiv ℝ Y x (proj x v))⟫_ℝ
    rw [← proj_inner_swap x, proj_eq_self_of_tangent (hYTan x hx)]
  have hCov := (contDiff_covD hY).continuous
  have h := actual_round_positive_trace_length hn f hY (covD Y) hCov hMetric hM hl hB hF hFirst
  apply h.trans
  have hExp : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hB hExp)
  have hMass := (hY.continuous.norm.pow 2).const_mul l⁻¹
  apply integral_mono
  · exact round_integrable_of_continuous (hMass.add (hCov.norm.pow 2))
  · have hJ : Continuous (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
      LinearMap.continuous_of_finiteDimensional _
    exact round_integrable_of_continuous (hMass.add ((hJ.comp hCov).norm.pow 2))
  · exact fun x => add_le_add_right (round_opNorm_sq_le_hsSq (covD Y x)) _

end YauGap.Recovery
