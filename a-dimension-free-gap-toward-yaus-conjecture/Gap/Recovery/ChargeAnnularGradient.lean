module

public import Gap.Recovery.PotentialHeatBand

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

/-- The short added annulus in (M.34) for a true smooth charge.
The forward density bounds are imposed only at the two heat pieces
used by the three-part estimate. -/
theorem actual_local_charge_short_annulus (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {s t r D₁ D₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hSource : ∀ w ∈ Icc t ((1+r)*t), ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        D₁*s/t)
    (hTarget : ∀ w ∈ Icc t ((1+r)*t), ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n (r*t+w/3) y x ∂μ) ≤ D₂*s/t) :
    (t/s^2)*(∫ x, ‖gradS (fun y => ∫ w in t..(1+r)*t,
        heatApply (kernel n) w (fun z => ρ z*g z) y) x‖^2 ∂heatObservationLaw μ (r*t)) ≤
      (3/2)*r^2*D₁*D₂*(∫ y, g y^2/V y ∂weighted ρ) := by
  let τ := weighted ρ
  let ν := heatObservationLaw μ (r*t)
  let F := fun y => ρ y*g y
  let M := ∫ y, g y^2/V y ∂τ
  let Q := (3*(D₁*s/t)*(D₂*s/t)/(2*t))*M
  have hτw : t ≤ (1+r)*t := by nlinarith only [mul_pos hr ht]
  have hrt : 0 < r*t := mul_pos hr ht
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hrt
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt (n : ℝ) := heatObservationLaw_support μ (r*t)
  have hF : ContDiff ℝ ∞ F := h.1.mul hg
  have hM : 0 ≤ M := integral_nonneg_of_ae (hPos.mono fun x hx => div_nonneg (sq_nonneg _) hx)
  have hSlice (w : ℝ) (hw : w ∈ Icc t ((1+r)*t)) :
      (∫ x, ‖gradS (heatApply (kernel n) w F) x‖^2 ∂ν) ≤ Q := by
    have hw₀ := ht.trans_le hw.1
    have hwn : ContDiff ℝ ∞ (heatApply (kernel n) w F) := (heat_solves hn hF).2.1 w hw₀
    have hGradC : Continuous (fun x => ‖gradS (heatApply (kernel n) w F) x‖^2) :=
      ((contDiff_gradS hwn).continuous.norm.pow 2)
    change (∫ x, ‖gradS (heatApply (kernel n) w F) x‖^2 ∂heatObservationLaw μ (r*t)) ≤ Q
    rw [heatObservationLaw_integral hn μ hμ hrt hGradC]
    have hw3 : 0 < w/3 := by positivity
    have h := round_local_charge_heat_gradient hn h hg hV hVInt hPos hgZero hRatio μ hμ
      hw3 hrt (show 0 ≤ D₁*s/t by positivity) (show 0 ≤ D₂*s/t by positivity)
      (hSource w hw) (hTarget w hw)
    rw [show 3*(w/3) = w by ring] at h
    apply h.trans
    change ((D₁*s/t)*(D₂*s/t)/(2*(w/3)))*M ≤ Q
    apply mul_le_mul_of_nonneg_right _ hM
    have hNum : 0 ≤ 3*(D₁*s/t)*(D₂*s/t) := by positivity
    change (D₁*s/t)*(D₂*s/t)/(2*(w/3)) ≤ 3*(D₁*s/t)*(D₂*s/t)/(2*t)
    have he : (D₁*s/t)*(D₂*s/t)/(2*(w/3)) = 3*(D₁*s/t)*(D₂*s/t)/(2*w) := by ring
    rw [he]
    exact div_le_div_of_nonneg_left hNum (by positivity)
      (mul_le_mul_of_nonneg_left hw.1 (by norm_num))
  have hI := heat_gradient_band_square hn ht hτw ν hν hF hSlice
  have h := mul_le_mul_of_nonneg_left hI (show 0 ≤ t/s^2 by positivity)
  refine h.trans_eq ?_
  change (t/s^2)*(((1+r)*t-t)^2*((3*(D₁*s/t)*(D₂*s/t)/(2*t))*M)) =
    (3/2)*r^2*D₁*D₂*M
  field_simp
  ring

end YauGap.Recovery
