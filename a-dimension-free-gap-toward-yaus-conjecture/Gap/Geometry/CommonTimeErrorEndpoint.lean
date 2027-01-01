module

public import Gap.Geometry.CommonPositivePrimitiveTime
public import Gap.Geometry.CommonWeakTangential

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint YauGap.Comparison
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The tangential time-error source can use the full positive band
primitive with a fixed factor of 96 and no extra source regularity. -/
theorem common_time_error_endpoint (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ Q.U)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1) :
    let τ := weighted ρ
    let E := commonRelativeStrain Q
    let μ := τ.withDensity (fun y => ENNReal.ofReal (E y))
    let σ t := Q.law.restrict (centralBand c C s Q.scale t)
    (∫⁻ w in Iic (Real.log T), ∫⁻ x, (∫⁻ l in Ioi (Real.exp w),
      ENNReal.ofReal (movingHeatTimeDensity (Real.exp w) l*l)*
        (∫⁻ y,positiveKernel n (l,x,y) ∂μ)) ∂σ (Real.exp w)) ≤
      ENNReal.ofReal 96*ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*
        ENNReal.ofReal (∫ x,E x ∂τ) := by
  intro τ E μ σ
  obtain ⟨hi,h₀,_⟩ := common_relative_strain Q hs
  have hM : μ univ = ENNReal.ofReal (∫ x,E x ∂τ) := by
    change (τ.withDensity (fun y => ENNReal.ofReal (E y))) univ = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi h₀]
  let : IsFiniteMeasure μ := ⟨by rw [hM]; exact ENNReal.ofReal_lt_top⟩
  have hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hX (t : ℝ) (ht : 0 < t) (x : Amb n) :
      (∫⁻ l in Ioi t,ENNReal.ofReal (movingHeatTimeDensity t l*l)*
        (∫⁻ y,positiveKernel n (l,x,y) ∂μ)) ≤ ENNReal.ofReal 96*positiveStressPrimitive μ t x := by
    have h₁ : (∫⁻ l in Ioi t,ENNReal.ofReal (movingHeatTimeDensity t l*l)*
        (∫⁻ y,positiveKernel n (l,x,y) ∂μ)) =
        ∫⁻ l in Ioi t,ENNReal.ofReal 96*(ENNReal.ofReal (timeKernel t l)*
          (∫⁻ y,positiveKernel n (l,x,y) ∂μ)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi t) measurableSet_Ioi] with l hl
      have hl₀ := ht.trans hl
      have h : movingHeatTimeDensity t l*l = 96*timeKernel t l := by
        rw [movingHeatTimeDensity,timeKernel_eq_power ht.le hl₀ hl.le,div_pow,
          show l^97 = l^96*l by ring]
        field_simp [hl₀.ne']
      rw [h,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96),mul_assoc]
    rw [h₁,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono_set (Ioi_subset_Ioi ht.le)) _
  have hA : (∫⁻ w in Iic (Real.log T),∫⁻ x,(∫⁻ l in Ioi (Real.exp w),
      ENNReal.ofReal (movingHeatTimeDensity (Real.exp w) l*l)*(∫⁻ y,positiveKernel n (l,x,y) ∂μ))
        ∂σ (Real.exp w)) ≤
      ∫⁻ w in Iic (Real.log T),ENNReal.ofReal 96*
        (∫⁻ x,positiveStressPrimitive μ (Real.exp w) x ∂σ (Real.exp w)) := by
    apply lintegral_mono
    intro w
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (hX (Real.exp w) (Real.exp_pos _))
  apply hA.trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hP := common_positive_primitive_pair_time Q hs hc hcc hT hTU hsmall hμ
  rw [logTime_formula hT,hM] at hP
  exact (mul_le_mul_right hP _).trans_eq (by rw [mul_assoc])

end YauGap.Geometry
