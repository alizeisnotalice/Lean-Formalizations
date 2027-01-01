module

public import Gap.Endpoint.EndpointHeatBounds
public import Gap.Endpoint.WeakCutoffMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

/-- The actual weak scalar cutoff multiplier (P:20) for a prescribed
profile of the second marker. Its multiplier constant uses the two
physical heat budgets of the value and first derivative and is
independent of the marker's regularization. -/
theorem second_marker_cutoff_multiplier {a : ℝ} (ha : 0 < a)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχC : HasCompactSupport χ)
    (hχB : ∀ y, χ y ∈ Icc 0 1) (hχ₀ : ∀ y ≤ a, χ y = 0) :
    ∃ C ≥ 0, ∀ {n : ℕ} (hn : 0 < n) {ρ Y : Amb n → ℝ} (hρ : Continuous ρ)
      {s t M D Hmass Hgrad : ℝ} (hs : 0 < s) (ht : 0 < t)
      (hM : 0 ≤ M) (hD : 0 ≤ D) (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad)
      (hρ₀ : ∀ᵐ y ∂round n, 0 ≤ ρ y) (hY : ContDiff ℝ ∞ Y) (F J : RoundDomain n)
      (hFB : ∀ᵐ y ∂round n, roundH2Value F y ∈ Icc 0 1)
      (hJB : ∀ᵐ y ∂round n, |roundH2Value J y| ≤ M)
      (hL : ∀ᵐ y ∂round n, |roundH2D n J y| ≤ D*ρ y/s)
      (hFmass : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y)^2/s) x ≤ ENNReal.ofReal Hmass)
      (hFgrad : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ‖roundH2Gradient F y‖^2) x ≤ ENNReal.ofReal Hgrad),
      (∫ x, (χ (roundH2Value F x))^2*‖roundH2Gradient J x‖^2*(Y x)^2 ∂round n) ≤
        (2*M*D*(((a^2)⁻¹*Hmass)/(1-Real.exp (-1)))+
          8*M^2*((C^2*Hgrad)/(1-Real.exp (-1))+1)) *
          ∫ x, t⁻¹*(Y x)^2+‖gradS Y x‖^2 ∂round n := by
  have hχ₁ : ContDiff ℝ 1 (deriv χ) := (show ContDiff ℝ (1+1) χ from hχ).deriv'
  obtain ⟨C,hC,hC'⟩ := exists_abs_bound_of_compact_support hχ₁.continuous hχC.deriv
  refine ⟨C,hC,?_⟩
  intro n hn ρ Y hρ s t M D Hmass Hgrad hs ht hM hD hMass hGrad hρ₀ hY F J hFB hJB hL hFmass hFgrad
  let w := roundH2Value F
  let dw := roundH2Gradient F
  let ζ := weakProfile F χ
  let dζ := weakProfileGradient F χ
  let μ := round n
  let R y := ρ y*(w y)^2/s
  let L y := ρ y*(ζ y)^2
  let U y := ‖dw y‖^2
  let V y := ‖dζ y‖^2
  have hZB : ∀ᵐ y ∂μ, |ζ y| ≤ 1 := Eventually.of_forall fun y => by
    change |χ (w y)| ≤ 1
    rw [abs_of_nonneg (hχB _).1]
    exact (hχB _).2
  have hJet : VolumeHOne ζ dζ := roundVolumeHOne_capped_comp F hχ hχC
  have hρi : Integrable ρ μ := (memLp_roundSupport (round_support n) hρ).integrable (by norm_num)
  have hWas := (Lp.memLp w).aestronglyMeasurable
  have hR : Integrable R μ := by
    apply (hρi.mul_bdd (hWas.pow 2) (c := 1) ?_).div_const s
    filter_upwards [hFB] with y hy
    change ‖(w y)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hy.1 hy.2
  have hLi : Integrable L μ := by
    apply hρi.mul_bdd (hJet.1.aestronglyMeasurable.pow 2) (c := 1)
    filter_upwards [hZB] with y hy
    change ‖(ζ y)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  let j := (a^2)⁻¹
  have hj : 0 ≤ j := inv_nonneg.mpr (sq_nonneg _)
  have hDom : L ≤ᵐ[μ] (s*j) • R := by
    filter_upwards [hZB,hρ₀] with y hy hρy
    have hLdom : (ζ y)^2 ≤ j*(w y)^2 := by
      by_cases hZ : ζ y = 0
      · rw [hZ,zero_pow (by norm_num : 2 ≠ 0)]
        exact mul_nonneg hj (sq_nonneg _)
      · have hA : a ≤ w y := by by_contra! hA; exact hZ (hχ₀ _ hA.le)
        have hT₀ : j*(a^2) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
        have hT₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hA 2) hj
        rw [hT₀] at hT₁
        rw [← sq_abs]
        exact (pow_le_one₀ (abs_nonneg _) hy).trans hT₁
    change ρ y*(ζ y)^2 ≤ s*j*(ρ y*(w y)^2/s)
    exact (mul_le_mul_of_nonneg_left hLdom hρy).trans_eq (by field_simp [hs.ne'] <;> ring)
  have hTrace : ∀ᵐ x ∂μ, positiveHeatPrimitive n t L x ≤ ENNReal.ofReal (s*((a^2)⁻¹*Hmass)) := by
    filter_upwards [round_support n,hFmass] with x hx hMassX
    apply (positiveHeatPrimitive_mono_source hn hx hLi (hR.const_mul (s*j)) hDom).trans
    change positiveHeatPrimitive n t ((s*j) • R) x ≤ _
    rw [positiveHeatPrimitive_smul n (mul_nonneg hs.le hj)]
    apply (mul_le_mul' le_rfl hMassX).trans_eq
    rw [← ENNReal.ofReal_mul (mul_nonneg hs.le hj)]
    congr 1
    change s*j*Hmass = s*(j*Hmass)
    ring
  have hUi : Integrable U μ := (Lp.memLp dw).integrable_norm_pow (p := 2) (by norm_num)
  have hVi : Integrable V μ := hJet.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hVDom : V ≤ᵐ[μ] C^2 • U := Eventually.of_forall fun y => by
    change ‖deriv χ (w y) • dw y‖^2 ≤ C^2*‖dw y‖^2
    rw [norm_smul,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC' _) 2) (sq_nonneg _)
  have hDeriv : ∀ᵐ x ∂μ, positiveHeatPrimitive n t V x ≤ ENNReal.ofReal (C^2*Hgrad) := by
    filter_upwards [round_support n,hFgrad] with x hx hGradX
    apply (positiveHeatPrimitive_mono_source hn hx hVi (hUi.const_mul (C^2)) hVDom).trans
    change positiveHeatPrimitive n t (C^2 • U) x ≤ _
    rw [positiveHeatPrimitive_smul n (sq_nonneg C),ENNReal.ofReal_mul (sq_nonneg C)]
    exact mul_le_mul' le_rfl hGradX
  exact actual_round_weak_cutoff_multiplier hn hρ hs ht hM hD (by positivity) (mul_nonneg (sq_nonneg C) hGrad)
    hρ₀ hJet hZB hY J hJB (hL.mono fun _ hy _ => hy) hTrace hDeriv

end YauGap.Endpoint
