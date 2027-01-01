module

public import Gap.Recovery.ChargePotentialObserved

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The actual scalar heat leaves the physical round probability invariant. -/
theorem heatObservationLaw_round_eq (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    heatObservationLaw (round n) t = round n := by
  unfold heatObservationLaw
  refine Eq.trans ?_ (withDensity_one (μ := round n))
  apply withDensity_congr_ae
  apply (round_support n).mono
  intro x hx
  change ENNReal.ofReal (∫ y, kernel n t y x ∂round n) = 1
  simp_rw [fun y => kernel_symm t y x]
  rw [kernel_mass hn ht hx, ENNReal.ofReal_one]

/-- The spherical volume bound for the gradient of the same local heat
potential as in the observation estimate. -/
theorem actual_charge_potential_volume (hn : 0 < n)
    {ρ g V U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    (hU : ContDiff ℝ ∞ U) (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {s t D : ℝ} (hs : 0 < s) (ht : 0 < t) (hD : 0 ≤ D)
    (hURep : ∀ x, ‖x‖ = Real.sqrt n →
      U x = s⁻¹*Endpoint.roundHeatPrimitive n t (fun y => ρ y*g y) x)
    (hSource : ∀ w ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D*s/t)*(w/t)^(-(51/100) : ℝ)) :
    s*(∫ x, ‖gradS U x‖^2 ∂round n) ≤
      chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)*D*(∫ y,g y^2/V y ∂weighted ρ) := by
  let D₂ := (t/s)*(2:ℝ)^(51/100 : ℝ)
  have hTarget (w : ℝ) (hw : w ∈ Ioc 0 t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y, kernel n (1*t+w/3) y x ∂round n) ≤
        (D₂*s/t)*(1+w/t)^(-(51/100) : ℝ) := by
    simp_rw [fun y => kernel_symm (1*t+w/3) y x]
    rw [kernel_mass hn (by linarith only [ht,hw.1]) hx]
    have he : D₂*s/t = (2:ℝ)^(51/100 : ℝ) := by dsimp only [D₂]; field_simp
    rw [he]
    have h₁ : 1+w/t ≤ 2 := by
      have : w/t ≤ 1 := (div_le_one ht).2 hw.2
      linarith only [this]
    have hp : 0 < 1+w/t := by have := div_pos hw.1 ht; positivity
    have h₂ := Real.rpow_le_rpow_of_nonpos hp h₁ (by norm_num : (-(51/100) : ℝ) ≤ 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg (by norm_num) _))
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  obtain ⟨U',hU',hURep',hObs⟩ := actual_charge_potential_observed hn h hg hV hVInt hPos hgZero hRatio
    (round n) (round_support n) hs ht (by norm_num : (0:ℝ) < 1) (by norm_num) hD
    (by dsimp only [D₂]; positivity) hSource hTarget
  have hSame : (∫ x, ‖gradS U' x‖^2 ∂round n) = ∫ x, ‖gradS U x‖^2 ∂round n := by
    apply integral_congr_ae
    exact (round_support n).mono fun x hx => by
      change ‖gradS U' x‖^2 = ‖gradS U x‖^2
      rw [gradS_eqOn_round hn hU' hU (fun y hy => (hURep' y hy).trans (hURep y hy).symm) hx]
  rw [one_mul,heatObservationLaw_round_eq hn ht,hSame,Real.one_rpow,mul_one] at hObs
  have hh := mul_le_mul_of_nonneg_left hObs (show 0 ≤ s/t by positivity)
  have h₁ : (s/t)*(t*(∫ x, ‖gradS U x‖^2 ∂round n)) = s*(∫ x, ‖gradS U x‖^2 ∂round n) := by
    field_simp
  have h₂ : (s/t)*(chargePotentialObservationConstant*D*D₂*(∫ y,g y^2/V y ∂weighted ρ)) =
      chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)*D*(∫ y,g y^2/V y ∂weighted ρ) := by
    dsimp only [D₂]
    field_simp <;> ring
  rwa [h₁,h₂] at hh

end YauGap.Recovery
