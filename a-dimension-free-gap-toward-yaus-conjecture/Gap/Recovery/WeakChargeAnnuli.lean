module

public import Gap.Recovery.WeakPotentialHeatBand
public import Gap.Recovery.ChargeAnnularGradient
public import Gap.Recovery.ChargeDyadicGradient

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving Heat InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- The short added annulus in (M.34) for a true smooth charge.
The forward density bounds are imposed only at the two heat pieces
used by the three-part estimate. -/
theorem actual_local_charge_short_annulus_weak (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n))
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
  have hF : MemLp F 2 (round n) := hg₂
  have hM : 0 ≤ M := integral_nonneg_of_ae (hPos.mono fun x hx => div_nonneg (sq_nonneg _) hx)
  have hSlice (w : ℝ) (hw : w ∈ Icc t ((1+r)*t)) :
      (∫ x, ‖gradS (heatApply (kernel n) w F) x‖^2 ∂ν) ≤ Q := by
    have hw₀ := ht.trans_le hw.1
    have hwn : ContDiff ℝ ∞ (heatApply (kernel n) w F) := round_heatApply_smooth_integrable hn hw₀ (hF.integrable (by norm_num))
    have hGradC : Continuous (fun x => ‖gradS (heatApply (kernel n) w F) x‖^2) :=
      ((contDiff_gradS hwn).continuous.norm.pow 2)
    change (∫ x, ‖gradS (heatApply (kernel n) w F) x‖^2 ∂heatObservationLaw μ (r*t)) ≤ Q
    rw [heatObservationLaw_integral hn μ hμ hrt hGradC]
    have hw3 : 0 < w/3 := by positivity
    have h := round_local_charge_heat_gradient_weak hn h hg hg₂ hV hVInt hPos hgZero hRatio μ hμ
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
  have hI := heat_gradient_band_square_weak hn ht hτw ν hν hF hSlice
  have h := mul_le_mul_of_nonneg_left hI (show 0 ≤ t/s^2 by positivity)
  refine h.trans_eq ?_
  change (t/s^2)*(((1+r)*t-t)^2*((3*(D₁*s/t)*(D₂*s/t)/(2*t))*M)) =
    (3/2)*r^2*D₁*D₂*M
  field_simp
  ring


/-- The single observed annulus in the dyadic proof of (M:33), in the
genuine round kernel and with scale dependence retained. -/
theorem actual_local_charge_dyadic_annulus_weak (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n))
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {s t r u D₁ D₂ β : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hβ : 0 ≤ β)
    (hSource : ∀ w ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D₁*s/t)*(w/t)^(-β))
    (hTarget : ∀ w ∈ Ioc 0 t, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n (r*t+w/3) y x ∂μ) ≤ (D₂*s/t)*(r+w/t)^(-β)) :
    (t/s^2)*(∫ x, ‖gradS (fun y => ∫ w in (u*t/2)..(u*t),
        heatApply (kernel n) w (fun z => ρ z*g z) y) x‖^2 ∂heatObservationLaw μ (r*t)) ≤
      ((3/4)*(2 : ℝ)^(2*β)*D₁*D₂*(∫ y,g y^2/V y ∂weighted ρ))*u^(1-β)*(r+u)^(-β) := by
  let τ := weighted ρ
  let ν := heatObservationLaw μ (r*t)
  let F := fun y => ρ y*g y
  let M := ∫ y,g y^2/V y ∂τ
  let a := u*t/2
  let b := u*t
  let Cs := (D₁*s/t)*(u/2)^(-β)
  let Ct := (D₂*s/t)*((r+u)/2)^(-β)
  let Q := (3*Cs*Ct/(u*t))*M
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := mul_pos hu ht
  have hab : a ≤ b := by dsimp only [a,b]; linarith only [hb]
  have hrt : 0 < r*t := mul_pos hr ht
  have hbt : b ≤ t := by dsimp only [b]; exact mul_le_of_le_one_left ht.le hu₁
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hrt
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt (n : ℝ) := heatObservationLaw_support μ (r*t)
  have hF : MemLp F 2 (round n) := hg₂
  have hM : 0 ≤ M := integral_nonneg_of_ae (hPos.mono fun x hx => div_nonneg (sq_nonneg _) hx)
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have hSlice (w : ℝ) (hw : w ∈ Icc a b) :
      (∫ x, ‖gradS (heatApply (kernel n) w F) x‖^2 ∂ν) ≤ Q := by
    have hw₀ := ha.trans_le hw.1
    have hwb : w ∈ Ioc 0 t := ⟨hw₀,hw.2.trans hbt⟩
    have hwn : ContDiff ℝ ∞ (heatApply (kernel n) w F) := round_heatApply_smooth_integrable hn hw₀ (hF.integrable (by norm_num))
    have hGradC : Continuous (fun x => ‖gradS (heatApply (kernel n) w F) x‖^2) :=
      ((contDiff_gradS hwn).continuous.norm.pow 2)
    change (∫ x, ‖gradS (heatApply (kernel n) w F) x‖^2 ∂heatObservationLaw μ (r*t)) ≤ Q
    rw [heatObservationLaw_integral hn μ hμ hrt hGradC]
    have hw3 : 0 < w/3 := by positivity
    have he : u/2 ≤ w/t := (le_div_iff₀ ht).mpr (by
      change u/2*t ≤ w
      rw [show u/2*t=a from by dsimp only [a]; ring]
      exact hw.1)
    have hsrc (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
        (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ Cs :=
      (hSource w hwb y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) he (neg_nonpos.mpr hβ)) (by positivity))
    have htgt (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        (∫ y, kernel n (r*t+w/3) y x ∂μ) ≤ Ct := by
      refine (hTarget w hwb x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr hβ)) (by positivity))
      linarith only [he,hr]
    have h := round_local_charge_heat_gradient_weak hn h hg hg₂ hV hVInt hPos hgZero hRatio μ hμ
      hw3 hrt hCs hCt hsrc htgt
    rw [show 3*(w/3) = w by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hM)
    have hC : 0 ≤ 3*Cs*Ct := by positivity
    have hUw : u*t ≤ 2*w := by dsimp only [a] at hw; linarith only [hw.1]
    change Cs*Ct/(2*(w/3)) ≤ 3*Cs*Ct/(u*t)
    rw [show Cs*Ct/(2*(w/3)) = 3*Cs*Ct/(2*w) by ring]
    exact div_le_div_of_nonneg_left hC hb hUw
  have hI := heat_gradient_band_square_weak hn ha hab ν hν hF hSlice
  have hFinal := mul_le_mul_of_nonneg_left hI (show 0 ≤ t/s^2 by positivity)
  refine hFinal.trans_eq ?_
  have hDiv (x : ℝ) (hx : 0 ≤ x) : (x/2)^(-β) = x^(-β)*(2 : ℝ)^β := by
    rw [Real.div_rpow hx (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
  have hProd : u*u^(-β) = u^(1-β) := by
    calc
      _ = u^(1 : ℝ)*u^(-β) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu,← sub_eq_add_neg]
  dsimp only [a,b,Q,Cs,Ct,M,τ]
  rw [hDiv u hu.le,hDiv (r+u) (by positivity),
    show 2*β=β+β by ring,Real.rpow_add (by norm_num : (0 : ℝ) < 2),← hProd]
  field_simp [hu.ne',ht.ne',hs.ne']
  ring

end YauGap.Recovery
