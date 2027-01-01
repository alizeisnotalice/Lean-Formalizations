module

public import Gap.Recovery.WeakChargePotentialObserved
public import Gap.Recovery.ClosedRecoveryCharge

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

/-- The weak round-volume gradient budget in (M:33) obtained by using
the normalized round measure as the starting law. -/
theorem actual_charge_potential_volume_weak (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun y => ρ y*g y) 2 (round n))
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ)) (hPos : ∀ᵐ x ∂weighted ρ,0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ,V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {s t D : ℝ} (hs : 0 < s) (ht : 0 < t) (hD : 0 ≤ D)
    (hSource : ∀ w ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x,kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D*s/t)*(w/t)^(-(51/100) : ℝ)) :
    let U := closedRecoveryPrimitive hn ht.le hg₂
    (1/s)*(∫ x,‖roundH2Gradient U x‖^2 ∂round n) ≤
      chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)*D*(∫ x,g x^2/V x ∂weighted ρ) := by
  intro U
  let C := (2:ℝ)^(51/100 : ℝ)
  let D₂ := C*(t/s)
  have hD₂ : 0 ≤ D₂ := by unfold D₂ C; positivity
  have hNorm (r : ℝ) (hr : 0 < r) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y,kernel n r y x ∂round n) = 1 := by
    exact (integral_congr_ae (ae_of_all _ fun y => kernel_symm r y x)).trans
      ((actual_heat_kernel hn).2.2.1 r hr x hx)
  have hTarget (w : ℝ) (hw : w ∈ Ioc 0 t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y,kernel n ((1:ℝ)*t+w/3) y x ∂round n) ≤
        (D₂*s/t)*((1:ℝ)+w/t)^(-(51/100) : ℝ) := by
    have hw₀ : 0 < w := hw.1
    rw [hNorm _ (by positivity) x hx,show D₂*s/t = C by unfold D₂; field_simp]
    have hP : (2:ℝ)^(-(51/100) : ℝ) ≤ (1+w/t)^(-(51/100) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith only [(div_le_one ht).2 hw.2]) (by norm_num)
    have h := mul_le_mul_of_nonneg_left hP (show 0 ≤ C from Real.rpow_nonneg (by norm_num) _)
    rwa [show C*(2:ℝ)^(-(51/100) : ℝ) = 1 by
      unfold C
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),add_neg_cancel,Real.rpow_zero]] at h
  have hObs : heatObservationLaw (round n) ((1:ℝ)*t) = round n := by
    unfold heatObservationLaw
    have he : (fun x : Amb n => ENNReal.ofReal (∫ y,kernel n (1*t) y x ∂round n)) =ᵐ[round n]
        (fun _ => 1) := by
      filter_upwards [round_support n] with x hx
      rw [hNorm _ (by simpa only [one_mul] using ht) x hx,ENNReal.ofReal_one]
    exact (withDensity_congr_ae he).trans withDensity_one
  have hEst := actual_charge_potential_observed_weak hn h hg hg₂ hV hVInt hPos hgZero hRatio
    (round n) (round_support n) hs ht (r := 1) zero_lt_one le_rfl hD hD₂ hSource hTarget
  rw [hObs,Real.one_rpow,mul_one] at hEst
  change (t/s^2)*(∫ x,‖roundH2Gradient U x‖^2 ∂round n) ≤
    chargePotentialObservationConstant*D*D₂*(∫ x,g x^2/V x ∂weighted ρ) at hEst
  have he := mul_le_mul_of_nonneg_left hEst (show 0 ≤ s/t by positivity)
  have hc : (s/t)*(t/s^2) = 1/s := by field_simp
  have hc' : (s/t)*(chargePotentialObservationConstant*D*D₂) =
      chargePotentialObservationConstant*C*D := by unfold D₂; field_simp
  rw [← mul_assoc,hc,← mul_assoc,hc'] at he
  exact he

end YauGap.Recovery
