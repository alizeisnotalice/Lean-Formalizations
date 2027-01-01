module

public import Gap.Geometry.LocalChargeDualM16

/-! # Weighted Cauchy–Schwarz for a localized vector source -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Moving
open scoped ContDiff InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 650000 in
theorem localized_vector_charge_cauchy (pair : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hp : ∀ x, 0 ≤ W x)
    {R Y : Amb n → Amb n} (hR : Measurable R) (hY : ContDiff ℝ ∞ Y)
    (hRB : ∀ᵐ x ∂weighted ρ, x ∉ B → R x = 0)
    (hR₀ : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → R x = 0)
    (hBudget : Integrable (fun x => ‖R x‖^2/W x) (weighted ρ))
    (hMass : Integrable W ((weighted ρ).restrict B)) :
    |∫ x, ρ x*⟪R x,Y x⟫_ℝ ∂round n| ≤
      Real.sqrt (∫ x, ‖R x‖^2/W x ∂weighted ρ)*Real.sqrt (∫ x, ‖Y x‖^2 ∂centralDensityLaw (weighted ρ) W B) := by
  let ν := weighted ρ
  let σ := centralDensityLaw ν W B
  let Z (x : Amb n) := (W x)⁻¹ • R x
  have hpσ : ∀ᵐ x ∂ν.restrict B, 0 ≤ W x := ae_of_all _ hp
  let : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hMass.2
  have hSupp : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae pair.2.2.1.2.1)
  have hY₂ : MemLp Y 2 σ := memLp_roundSupport hSupp hY.continuous
  have hmZ : Measurable Z := hW.inv.smul hR
  have hZnorm (x : Amb n) : ‖Z x‖ = ‖R x‖/W x := by
    rw [show Z x = (W x)⁻¹ • R x from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp x)),
      div_eq_mul_inv,mul_comm]
  have hZ₂ : MemLp (fun x => ‖Z x‖) 2 σ := by
    simp_rw [hZnorm]
    exact local_ratio_budget hW hR.norm hpσ hBudget
  have hZcost : (∫ x, ‖Z x‖^2 ∂σ) = ∫ x, ‖R x‖^2/W x ∂ν := by
    rw [centralDensityLaw_integral hW hpσ]
    simp_rw [hZnorm]
    rw [← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hRB] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      by_cases hz : W x = 0
      · simp [hz]
      · field_simp
    · rw [indicator_of_notMem hxB,hx hxB,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_div]
  have hPair : (∫ x, ⟪Z x,Y x⟫_ℝ ∂σ) = ∫ x, ρ x*⟪R x,Y x⟫_ℝ ∂round n := by
    rw [centralDensityLaw_integral hW hpσ]
    have hEq : (∫ x in B, W x*⟪Z x,Y x⟫_ℝ ∂ν) = ∫ x in B, ⟪R x,Y x⟫_ℝ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hR₀] with x hx
      change W x*⟪(W x)⁻¹ • R x,Y x⟫_ℝ = _
      rw [real_inner_smul_left,← mul_assoc]
      by_cases hz : W x = 0
      · simp [hx hz]
      · rw [mul_inv_cancel₀ hz,one_mul]
    rw [hEq,← integral_indicator hB]
    have hE : B.indicator (fun x => ⟪R x,Y x⟫_ℝ) =ᵐ[ν] fun x => ⟪R x,Y x⟫_ℝ := by
      filter_upwards [hRB] with x hx
      by_cases hb : x ∈ B
      · exact indicator_of_mem hb _
      · rw [indicator_of_notMem hb,hx hb,inner_zero_left]
    rw [integral_congr_ae hE,weighted_integral_eq_mul pair]
  have hi : Integrable (fun x => ‖Z x‖*‖Y x‖) σ :=
    memLp_one_iff_integrable.mp (hZ₂.mul hY₂.norm)
  have hm : Integrable (fun x => |⟪Z x,Y x⟫_ℝ|) σ :=
    hi.mono' (continuous_abs.comp_aestronglyMeasurable
      (hmZ.aestronglyMeasurable.inner hY₂.aestronglyMeasurable))
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_abs]; exact abs_real_inner_le_norm _ _)
  have hc := integral_abs_mul_le_sqrt_mul_sqrt hZ₂ hY₂.norm
  simp only [abs_of_nonneg (norm_nonneg _)] at hc
  rw [← hPair,← hZcost]
  exact (abs_integral_le_integral_abs).trans ((integral_mono hm hi fun _ => abs_real_inner_le_norm _ _).trans hc)

end YauGap.Geometry
