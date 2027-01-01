module

public import Gap.Recovery.WeightedSourceHeat
public import Gap.Geometry.TensorHeatHilbertSchmidt
public import Gap.Angular.SampledCurlSource

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The norm of the genuinely transported signed normal charge is bounded
by the scalar heat of its absolute value. -/
theorem actual_normal_charge_heat_norm_le (hn : 0 < n)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖Geometry.tensorCoordinates (tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g) x)‖ ≤
      heatApply (kernel n) t (fun y => ρ y*|g y|) x := by
  let F := fun y => ρ y*|g y|
  have hF : Continuous F := h.1.continuous.mul hg.continuous.abs
  change _ ≤ heatApply (kernel n) t F x
  rw [← scalarRotationHeat_eq_heatApply hn ht hF hx]
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let P := normalChargeTensor ρ A g
  let μ := tensorHeatLaw n hn t.toNNReal
  have hP := (normalChargeTensor_smooth h hg).continuous
  have hJ : Integrable (fun j => J (rotateTensor j P x)) μ :=
    (J.continuous.comp (continuous_rotateTensor hP x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ‖J (∫ j, rotateTensor j P x ∂μ)‖ ≤ _
  rw [← J.integral_comp_comm (rotateTensor_integrable hn t.toNNReal hP x)]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono hJ.norm
  · exact ((h.1.continuous.mul hg.continuous.abs).comp
      (continuous_subtypeVal.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro j
    let y := (j : End n) x
    have hy : ‖y‖ = Real.sqrt n := by rw [show y = (j : End n) x from rfl, Unitary.norm_map,hx]
    have hEq : ‖J (rotateTensor j P x)‖ = ‖J (P y)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsSq_rotateTensor j P x)
    have hNorm : ‖J (complement A y)‖ ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      simp only [one_pow]
      exact complement_hsSq_le_one hn hy (h.2.2.2 y hy).2.1
    have hρ := (h.2.2.2 y hy).1.le
    change ‖J (rotateTensor j P x)‖ ≤ ρ y*|g y|
    rw [hEq,show P y = (ρ y*g y) • complement A y from rfl,map_smul,norm_smul,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg hρ]
    exact mul_le_of_le_one_right (mul_nonneg hρ (abs_nonneg _)) hNorm

/-- The scalar source density bound controls the Hilbert--Schmidt square
of the actual rotated normal tensor in (M:33). -/
theorem actual_normal_charge_heat_budget (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {t D : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hDensity : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n t y x ∂((weighted ρ).withDensity (fun y => ENNReal.ofReal (V y)))) ≤ D) :
    (∫ x, hsSq (tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g) x) ∂round n) ≤
      D*(∫ x, g x^2/V x ∂weighted ρ) := by
  let R := tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g)
  let F := fun y => ρ y*|g y|
  have hF : Continuous F := h.1.continuous.mul hg.continuous.abs
  have hR : Continuous (fun x => hsSq (R x)) := continuous_hsSq.comp
    (tensorRotationHeat_contDiff hn t.toNNReal (normalChargeTensor_smooth h hg)).continuous
  have hL : (∫ x, hsSq (R x) ∂round n) ≤ ∫ x, (heatApply (kernel n) t F x)^2 ∂round n := by
    refine integral_mono_ae
      ((memLp_roundSupport (round_support n) hR).integrable (by norm_num))
      ((memLp_roundSupport (round_support n) ((round_heat_contDiff_of_continuous hn ht hF).continuous.pow 2)).integrable (by norm_num)) ?_
    exact (round_support n).mono fun _ hx =>
      pow_le_pow_left₀ (norm_nonneg _) (actual_normal_charge_heat_norm_le hn h hg ht hx) 2
  have hZero : ∀ᵐ x ∂weighted ρ, V x = 0 → |g x| = 0 :=
    hgZero.mono fun x hx he => by rw [hx he,abs_zero]
  have hRatio' : Integrable (fun x => |g x|^2/V x) (weighted ρ) := by
    simpa only [sq_abs] using hRatio
  have h := round_weighted_source_heatL2_of_continuous hn h hg.continuous.abs hV hVInt hPos
    hZero hRatio' ht hD hDensity
  exact hL.trans (by simpa only [sq_abs] using h)

end YauGap.Recovery
