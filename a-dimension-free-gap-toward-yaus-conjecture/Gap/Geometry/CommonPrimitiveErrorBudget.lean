module

public import Gap.Geometry.CommonPrimitiveErrorBand

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint
open scoped ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1600000 in
/-- The common primitive-gradient part of (W.18a), with the exact
positive band restriction and complete logarithmic-time range. -/
theorem common_primitive_error_log_budget (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {T c₀ C₀ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hc : 0 < c₀) (hcc : c₀ ≤ C₀)
    (hTU : 2*T ≤ Q.U) (hCut : 4*cutoffTime T ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*T^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*T^36 ≤ 1)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hN : (4*10^9 : ℝ) ≤ -Real.log T) (hLog : Real.log C₀ ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let v := Q.scale
    let σ := fun t => Q.law.restrict (centralBand c₀ C₀ s v t)
    let W := Q.weight
    let F := commonOmittedWeight Q
    let P := 68*(D:ℝ)/Real.log 2
    let B := 24*C₀*Real.exp 1935000
    let J := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let K₀ := ∫ x,W x ∂τ
    let K₁ := ∫ x,commonFisherBase Q x ∂τ
    let K₂ := commonCorrectionMass Q
    let B₂ := (64*C₀*J)*(2*K₁+(1+2*P^2)*K₀)
    let B₃ := 4*C₀*B*(6/(13/4)+10/92)*K₂
    let B₇ := 4*C₀*B*(K₀+K₂*Q.U^4)*(48/96)
    (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal
      (‖scalePrimitiveGradient v (Real.exp w) x-
        stressHeatPrimitiveGradient τ (W-F (Real.exp w)) (Real.exp w) (cutoffTime (Real.exp w)) x‖^2)
      ∂σ (Real.exp w)) ≤ ENNReal.ofReal ((B₂/2+B₃/3+B₇/7)*s^2) := by
  let τ := weighted ρ
  let v := Q.scale
  let σ := fun t => Q.law.restrict (centralBand c₀ C₀ s v t)
  let W := Q.weight
  let F := commonOmittedWeight Q
  let P := 68*(D:ℝ)/Real.log 2
  let B := 24*C₀*Real.exp 1935000
  let J := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let K₀ := ∫ x,W x ∂τ
  let K₁ := ∫ x,commonFisherBase Q x ∂τ
  let K₂ := commonCorrectionMass Q
  let B₂ := (64*C₀*J)*(2*K₁+(1+2*P^2)*K₀)
  let B₃ := 4*C₀*B*(6/(13/4)+10/92)*K₂
  let B₇ := 4*C₀*B*(K₀+K₂*Q.U^4)*(48/96)
  let I := Iic (Real.log T)
  let M₀ := fun w => ∫⁻ x, ENNReal.ofReal (‖scalePrimitiveGradient v (Real.exp w) x-
      stressHeatPrimitiveGradient τ (W-F (Real.exp w)) (Real.exp w) (cutoffTime (Real.exp w)) x‖^2)
        ∂σ (Real.exp w)
  let g (B : ℝ) (a : ℕ) := fun w => ENNReal.ofReal (B*s^2*(Real.exp w)^a)
  have hC₀ := hc.trans_le hcc
  have hK₀ : 0 ≤ K₀ := integral_nonneg (Q.weight_bounded hs.le).1
  have hK₁ : 0 ≤ K₁ := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    exact add_nonneg ((Q.weight_bounded hs.le).1 x) (div_nonneg (hx.2.2.1 _) ((Q.weight_bounded hs.le).1 x))
  have hK₂ : 0 ≤ K₂ := commonCorrectionMass_nonneg Q
  have hJ : 0 ≤ J := by unfold J bandHeatConstant; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hB₂ : 0 ≤ B₂ := by unfold B₂; positivity
  have hB₃ : 0 ≤ B₃ := by unfold B₃; positivity
  have hB₇ : 0 ≤ B₇ := by unfold B₇; positivity
  have hPt : ∀ᵐ w ∂volume.restrict I, M₀ w ≤ g B₂ 2 w+g B₃ 3 w+g B₇ 7 w := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic] with w hw
    let t := Real.exp w
    have ht : 0 < t := Real.exp_pos _
    have htT : t ≤ T := (Real.le_log_iff_exp_le hT).mp hw
    have htU : 2*t ≤ Q.U := by linarith only [htT,hTU]
    have hcut : 4*cutoffTime t ≤ Q.U := by
      have h := Real.rpow_le_rpow ht.le htT (by norm_num : 0 ≤ (11/12:ℝ))
      change cutoffTime t ≤ cutoffTime T at h
      linarith only [h,hCut]
    have h₄₈ := pow_le_pow_left₀ ht.le htT 48
    have h₃₆ := pow_le_pow_left₀ ht.le htT 36
    have hs₀ := (mul_le_mul_of_nonneg_left h₄₈ (show 0 ≤ C₀*(2^52:ℝ) by positivity)).trans htSmall
    have hs₁ := (mul_le_mul_of_nonneg_left h₃₆ (show 0 ≤ C₀*(2^196:ℝ) by positivity)).trans hSmall
    have hs₂ := (mul_le_mul_of_nonneg_left h₄₈ (show 0 ≤ C₀*Real.exp 1920000*(2^52:ℝ)
      by positivity)).trans hsmall
    have hlog := Real.log_le_log ht htT
    exact common_primitive_error_band Q hs ht
      (htT.trans hT₁) hc hcc htU hcut hs₀ hs₁ hs₂ (by linarith only [hN,hlog]) (by linarith only [hLog,hlog]) hD
  change (∫⁻ w in I, M₀ w) ≤ ENNReal.ofReal ((B₂/2+B₃/3+B₇/7)*s^2)
  refine (lintegral_mono_ae hPt).trans ?_
  have hg (B : ℝ) (a : ℕ) : Measurable (g B a) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.pow_const a))
  have hg₂₃ : Measurable (fun w => g B₂ 2 w+g B₃ 3 w) := (hg B₂ 2).add (hg B₃ 3)
  rw [lintegral_add_left hg₂₃,lintegral_add_left (hg B₂ 2)]
  have hInt (B : ℝ) (hB : 0 ≤ B) (a : ℕ) (ha : 0 < a) :
      (∫⁻ w in I, g B a w) ≤ ENNReal.ofReal ((B/a)*s^2) := by
    unfold g
    have hB₀ : 0 ≤ B*s^2 := by positivity
    simp_rw [ENNReal.ofReal_mul hB₀]
    have hm : Measurable (fun w : ℝ => ENNReal.ofReal ((Real.exp w)^a)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.pow_const a)
    have he := log_time_power_lintegral (a := (a:ℝ)) (by exact_mod_cast ha) hT
    simp only [Real.rpow_natCast] at he
    rw [lintegral_const_mul _ hm,he,← ENNReal.ofReal_mul hB₀]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (B*s^2)*(1/a) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by positivity)) hB₀
      _ = _ := by ring
  refine (add_le_add (add_le_add (hInt B₂ hB₂ 2 (by norm_num)) (hInt B₃ hB₃ 3 (by norm_num)))
    (hInt B₇ hB₇ 7 (by norm_num))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end YauGap.Geometry
