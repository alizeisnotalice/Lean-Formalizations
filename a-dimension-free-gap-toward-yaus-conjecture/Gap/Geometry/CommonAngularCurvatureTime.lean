module

public import Gap.Geometry.CommonAngularCurvature
public import Gap.Core.Comparison.CommonRow
public import Gap.Endpoint.CommonLawMassBudget

/-! # Full logarithmic-time cost of the actual common curvature term -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Comparison YauGap.Transfer YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1500000 in
theorem actual_common_angular_curvature_budget (B : Transport.Range S c C T)
    (hCut : 4*cutoffTime T ≤ S.U)
    (hSmall₁ : C*(2^52 : ℝ)*T^48 ≤ 1) (hSmall₂ : C*(2^196 : ℝ)*T^36 ≤ 1)
    {b H : ℝ} (hb : 0 ≤ b) (hH : 0 ≤ H) (G W : ℝ → Amb n → ℝ)
    (hInput : ∀ᵐ t ∂logTime T, Charge (G t) ∧ Charge (W t) ∧ raw (ρ*W t) ≤ S.law ∧
      (∀ᵐ x ∂weighted ρ, G t x ≤ H*S.weight x ∧
        (G t x ≠ 0 → x ∈ centralBand c C s S.scale t ∧ scalePrimitive S.scale t x ≤ b*s))) :
    (∫⁻ t,movingPareto (fun z => ENNReal.ofReal
      |physicalAngularCurvature hn ρ A 0 (min (z*t) (cutoffTime t)) (G t) (W t)|) ∂logTime T) ≤
      ENNReal.ofReal (4*b*s*H*commonBandLength c C*(∑ i ∈ S.indices,
        S.c i*((S.component i).M^2*‖weightedH2Value p (S.component i).q‖^2))) := by
  let τ := weighted ρ
  let P := 4*b*s*H
  let V (t : ℝ) := centralBand c C s S.scale t
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let : IsFiniteMeasure S.law := ⟨by
    exact ((S.law_mass_sq_budget B.hs.le)).trans_lt ENNReal.ofReal_lt_top⟩
  have hLaw : S.law ≪ τ := withDensity_absolutelyContinuous _ _
  have hSupp : ∀ᵐ x ∂S.law, ‖x‖ = Real.sqrt n := hLaw.ae_le pair.2.2.1.2.1
  have hs := B.hs
  have hP : 0 ≤ P := by unfold P; positivity
  have hPt : ∀ᵐ t ∂logTime T, movingPareto (fun z => ENNReal.ofReal
      |physicalAngularCurvature hn ρ A 0 (min (z*t) (cutoffTime t)) (G t) (W t)|) ≤
      ENNReal.ofReal P*(∫⁻ x in V t, (1 : ℝ≥0∞) ∂S.law) := by
    filter_upwards [hInput,ae_time T] with t hIt ht
    have hC : 0 < C := B.hc.trans_le B.hcc
    have hct : 4*cutoffTime t ≤ S.U := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : 0 ≤ (11/12:ℝ))) (by norm_num)).trans hCut
    have hSm₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (show 0 ≤ C*(2^52:ℝ) by positivity)).trans hSmall₁
    have hSm₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 36)
      (show 0 ≤ C*(2^196:ℝ) by positivity)).trans hSmall₂
    have hGt : ∀ᵐ x ∂τ, G t x ≠ 0 → S.scale t x ≤ C*s ∧ scalePrimitive S.scale t x ≤ b*s :=
      hIt.2.2.2.mono fun x hx hN => ⟨(hx.2 hN).1.2,(hx.2 hN).2⟩
    refine (actual_common_angular_curvature_pareto S B.hs ht.1 hC (B.time ht).1 hct hSm₁ hSm₂
      hIt.1 hIt.2.1 hIt.2.2.1 hGt).trans ?_
    have hm : MeasurableSet (V t) := Transport.band_measurable S B.hs.le c C t
    have hf : AEMeasurable (fun x => ENNReal.ofReal (S.weight x)) τ := (S.weight_bounded B.hs.le).2.1.aemeasurable.ennreal_ofReal
    have hM : (∫⁻ x,ENNReal.ofReal (G t x) ∂τ) ≤ ENNReal.ofReal H*(∫⁻ x in V t, (1 : ℝ≥0∞) ∂S.law) := by
      rw [← lintegral_indicator hm]
      unfold CommonPhysicalSources.law
      rw [lintegral_withDensity_eq_lintegral_mul₀ hf (measurable_const.indicator hm).aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hIt.2.2.2] with x hx
      change ENNReal.ofReal (G t x) ≤ ENNReal.ofReal H*
        (ENNReal.ofReal (S.weight x)*(V t).indicator (fun _ => (1:ℝ≥0∞)) x)
      by_cases hB : x ∈ V t
      · rw [indicator_of_mem hB,mul_one,← ENNReal.ofReal_mul hH]
        exact ENNReal.ofReal_le_ofReal hx.1
      · have hZ : G t x = 0 := not_ne_iff.mp (fun hN => hB (hx.2 hN).1)
        rw [hZ,indicator_of_notMem hB,ENNReal.ofReal_zero,mul_zero,mul_zero]
    refine (mul_le_mul_right hM _).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (show 0 ≤ (4:ℝ)*b*s by positivity)]
  refine (lintegral_mono_ae hPt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hB := common_fixed_band_time_lintegral B hSupp (f := fun _ => (1 : ℝ≥0∞))
    aemeasurable_const
  rw [lintegral_const,one_mul] at hB
  have hEnd := hB.trans (mul_le_mul_right (S.law_mass_sq_budget B.hs.le) _)
  refine (mul_le_mul_right hEnd _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hP,← ENNReal.ofReal_mul
    (mul_nonneg hP (commonBandLength_nonneg B.hc B.hcc))]

end YauGap.Geometry
