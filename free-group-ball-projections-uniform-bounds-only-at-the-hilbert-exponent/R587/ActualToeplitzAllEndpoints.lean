module
public import R587.ActualTracialOne
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

theorem actual_continuous_toeplitz_contraction_one (τ:ComplexTracialState A)(hk:0<k)(f:C(Circle,A)):
    freeTracialNorm (matrixTracialState τ hk).realTrace (toeplitzMatrix f) 1≤
      ∫ z,freeMoment τ.realTrace (star (f z)*f z) (1/2) ∂circleProbability:=by
  have H:=actual_tracial_map_contraction_one (continuousTracialState circleProbability τ) (matrixTracialState τ hk)
    (toeplitzMatrixCLM hk) (toeplitzAdjointCLM hk) (toeplitzAdjointMap_norm hk) (toeplitz_trace_adjoint τ hk) f
  rw [toeplitzMatrixCLM_apply] at H
  unfold freeTracialNorm at H
  rw [continuousTrace_pmoment circleProbability τ f (by norm_num:0<(1:ℝ))] at H
  simpa [freeTracialNorm,Real.rpow_one] using H

theorem actual_restricted_toeplitz_contraction_one (τ:ComplexTracialState A)(hk:0<k)
    (S:Set Circle)(hS:IsClosed S)(hne:S.Nonempty)(f:C(Circle,A)):
    freeTracialNorm (matrixTracialState τ hk).realTrace (toeplitzRestricted S f) 1≤
      ∫ z in S,freeMoment τ.realTrace (star (f z)*f z) (1/2) ∂circleProbability:=by
  have hL:= (freeTracialNorm_continuous (matrixTracialState τ hk) (by norm_num:0<(1:ℝ))).tendsto _ |>.comp (toeplitzMatrix_cutoff_tendsto S hS hne f (k:=k))
  have hR:=cutoffData_moment_tendsto τ S hS hne f (by norm_num:0<(1:ℝ))
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n=>actual_continuous_toeplitz_contraction_one τ hk (cutoffData S n f))

theorem toeplitzRestricted_congr (S:Set Circle)(hS:MeasurableSet S)(f g:C(Circle,A))(h:EqOn f g S):
    toeplitzRestricted (k:=k) S f=toeplitzRestricted S g:=by
  unfold toeplitzRestricted
  exact setIntegral_congr_fun hS fun z hz=>by rw [h hz]

theorem toeplitzRestricted_norm_global (hk:0<k)(S:Set Circle)(hS:IsClosed S)(hne:S.Nonempty)(f:C(Circle,A)):
    ‖toeplitzRestricted (k:=k) S f‖≤‖f‖:=by
  apply le_of_tendsto (continuous_norm.tendsto _ |>.comp (toeplitzMatrix_cutoff_tendsto S hS hne f (k:=k)))
  exact Eventually.of_forall fun n=>(toeplitzMatrix_norm hk (cutoffData S n f)).trans
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z=>by
      change ‖closedCutoff S n z•f z‖≤‖f‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (closedCutoff_nonneg S n z)]
      exact (mul_le_mul_of_nonneg_right (closedCutoff_le_one S n z) (norm_nonneg _)).trans (by simpa using f.norm_coe_le_norm z))

/-- The true operator-norm endpoint with the supremum only on S,
not the potentially larger ambient supremum. -/
theorem actual_restricted_toeplitz_infinity (hk:0<k)(S:Set Circle)(hS:IsClosed S)(hne:S.Nonempty)
    (f:C(Circle,A)){C:ℝ}(hC:0≤C)(hf:∀z∈S,‖f z‖≤C):
    ‖toeplitzRestricted (k:=k) S f‖≤C:=by
  rcases eq_or_lt_of_le hC with h0|hC₀
  · have he:EqOn f (0:C(Circle,A)) S:=fun z hz=>norm_eq_zero.mp (le_antisymm ((hf z hz).trans_eq h0.symm) (norm_nonneg _))
    rw [toeplitzRestricted_congr S hS.measurableSet f 0 he]
    simpa [toeplitzRestricted,matrixDiag_apply,matrixDiag] using hC
  let g:C(Circle,A):=⟨fun z=>(C/max C ‖f z‖)•f z,
    (continuous_const.div (continuous_const.max f.continuous.norm) (fun z=>(lt_of_lt_of_le hC₀ (le_max_left _ _)).ne')).smul f.continuous⟩
  have he:EqOn f g S:=by
    intro z hz
    change f z=(C/max C ‖f z‖)•f z
    rw [max_eq_left (hf z hz),div_self hC₀.ne',one_smul]
  have hgn:‖g‖≤C:=(ContinuousMap.norm_le _ hC).mpr fun z=>by
    change ‖(C/max C ‖f z‖)•f z‖≤C
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hD:0 < max C ‖f z‖:=hC₀.trans_le (le_max_left _ _)
    calc
      _≤C/max C ‖f z‖*max C ‖f z‖:=mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hC hD.le)
      _=C:=div_mul_cancel₀ _ hD.ne'
  rw [toeplitzRestricted_congr S hS.measurableSet f g he]
  exact (toeplitzRestricted_norm_global hk S hS hne g).trans hgn

end R587
