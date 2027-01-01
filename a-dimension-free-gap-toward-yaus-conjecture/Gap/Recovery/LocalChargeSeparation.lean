module

public import Gap.Recovery.ChargeLocalFieldBudget
public import Gap.Recovery.ChargeNormalHeatBudget
public import Gap.Recovery.ChargePotentialVolume

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint InnerProductSpace Moving
open scoped ContDiff Topology InnerProductSpace TensorProduct ENNReal

variable {n : ℕ}

/-- The second bound in (M:33) for the actual local potential, at a single
observation time. It uses the forward estimates for the restricted positive
source measure and the two corrected-Hessian costs. -/
theorem actual_local_charge_separation (hn : 2 ≤ n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {f U b g V : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U)
    (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {s t D : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1) (hD : 0 ≤ D)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hLocal : ∀ x ∈ B, ‖x‖ = Real.sqrt n → b x = g x)
    (hURep : ∀ x, ‖x‖ = Real.sqrt n →
      U x = s⁻¹*Endpoint.roundHeatPrimitive n t (fun y => ρ y*g y) x)
    (hSource : ∀ w ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D*s/t)*(w/t)^(-(51/100) : ℝ))
    (hFull : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n t x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D*s/t) :
    let Q := tensorRotationHeat (by omega : 0 < n) (Real.toNNReal t)
    let S := Q (normalChargeTensor ρ A g)
    let Z := correctedTensor ρ A s f b
    let R := correctedTensor ρ A s U g-S
    let Y := gradS (f-U)
    let Φ := fun w => Real.sqrt t • sphereBivector n w (Y w)
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    (∫ x, (s/t)*‖Φ x‖^2 + s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ∂(round n).restrict B) ≤
      8*s*(∫ x,‖gradS f x‖^2 ∂(round n).restrict B) +
        (6*t/s)*((∫ x,hsSq (Z x) ∂(round n).restrict B)+(∫ x,hsSq (R x) ∂round n)) +
        (8*chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)+6)*D*
          (∫ x,g x^2/V x ∂weighted ρ) := by
  have hn₀ : 0 < n := by omega
  have hField := actual_charge_local_field_energy hn h hf hU hb hg hs ht ht₁ hB hLocal
  have hVol := actual_charge_potential_volume hn₀ h hg hU hV hVInt hPos hgZero hRatio hs ht hD hURep hSource
  have hTensor := actual_normal_charge_heat_budget hn₀ h hg hV hVInt hPos hgZero hRatio ht
    (show 0 ≤ D*s/t by positivity) hFull
  have hTensor' := mul_le_mul_of_nonneg_left hTensor (show 0 ≤ 6*t/s by positivity)
  have hCancel : (6*t/s)*(D*s/t*(∫ x,g x^2/V x ∂weighted ρ)) =
      6*D*(∫ x,g x^2/V x ∂weighted ρ) := by field_simp <;> ring
  rw [hCancel] at hTensor'
  dsimp only at hField ⊢
  linarith only [hField,hVol,hTensor']

end YauGap.Recovery
