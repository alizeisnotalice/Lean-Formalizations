module

public import Gap.Recovery.ChargeShortTimeIdentity
public import Gap.Recovery.ChargeAnnularGradient
public import Gap.Recovery.ChargePotentialObserved
public import Gap.Endpoint.TransferWedge

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct ENNReal

variable {n : ℕ}

/-- The fixed bivector representation is an isometry on the physical
sphere's tangent space, including for observed volume laws. -/
theorem integral_tangent_bivector_normSq (hn : 0 < n) (ν : Measure (Amb n))
    (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) {Y : Amb n → Amb n}
    (hTan : ∀ᵐ x ∂ν, ⟪Y x,x⟫_ℝ = 0) (a : ℝ) :
    (∫ x, ‖a • sphereBivector n x (Y x)‖^2 ∂ν) = a^2*(∫ x,‖Y x‖^2 ∂ν) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hν,hTan] with x hx hTx
  change ‖a • sphereBivector n x (Y x)‖^2 = a^2*‖Y x‖^2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sphereBivector_norm_sq_tangent hn hx hTx]

/-- The short annular remainder in the actual probability estimate of
(M:35) has exactly the physical (r^2) budget of (M:34). -/
theorem actual_short_time_bivector_annulus_budget (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    (J : ℝ → Amb n → ℝ)
    (hDiff : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x, ‖x‖ = Real.sqrt n →
      gradS (J b) x-gradS (J a) x = gradS (fun y => ∫ w in a..b, heatApply (kernel n) w (fun z => ρ z*g z) y) x)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {s t r D₁ D₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hSource : ∀ w ∈ Icc t ((1+r)*t), ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D₁*s/t)
    (hTarget : ∀ w ∈ Icc t ((1+r)*t), ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n (r*t+w/3) y x ∂μ) ≤ D₂*s/t) :
    (∫ x, ‖(Real.sqrt t/s) • sphereBivector n x (gradS (J (t+r*t)) x-gradS (J t) x)‖^2 ∂heatObservationLaw μ (r*t)) ≤
      (3/2)*r^2*D₁*D₂*(∫ y, g y^2/V y ∂weighted ρ) := by
  let ν := heatObservationLaw μ (r*t)
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n := heatObservationLaw_support μ (r*t)
  have hI := integral_tangent_bivector_normSq hn ν hν (Y := fun x => gradS (J (t+r*t)) x-gradS (J t) x)
    (hν.mono fun x hx => by
      change ⟪gradS (J (t+r*t)) x-gradS (J t) x,x⟫_ℝ = 0
      simp only [inner_sub_left,gradS,proj_tangent hn hx,sub_zero]) (Real.sqrt t/s)
  change _ ≤ _
  rw [hI,div_pow,Real.sq_sqrt ht.le]
  have hA : (∫ x, ‖gradS (J (t+r*t)) x-gradS (J t) x‖^2 ∂ν) =
      ∫ x, ‖gradS (fun y => ∫ w in t..(1+r)*t, heatApply (kernel n) w (fun z => ρ z*g z) y) x‖^2 ∂ν := by
    apply integral_congr_ae
    exact hν.mono fun x hx => by
      change ‖gradS (J (t+r*t)) x-gradS (J t) x‖^2 = _
      rw [show t+r*t=(1+r)*t by ring,hDiff t ((1+r)*t) ht (by nlinarith only [mul_pos hr ht]) x hx]
  rw [hA]
  exact actual_local_charge_short_annulus hn h hg hV hVInt hPos hgZero hRatio μ hμ hs ht hr hD₁ hD₂ hSource hTarget

/-- The potential's fixed bivector in (M:36) has the observation bound
of (M:33), for any smooth representative of the same primitive. -/
theorem actual_observed_potential_bivector_budget (hn : 0 < n)
    {ρ g V j : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    (hj : ContDiff ℝ ∞ j)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {s t r D₁ D₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hjRep : ∀ x, ‖x‖ = Real.sqrt n → j x = Endpoint.roundHeatPrimitive n t (fun y => ρ y*g y) x)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hSource : ∀ w ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D₁*s/t)*(w/t)^(-(51/100) : ℝ))
    (hTarget : ∀ w ∈ Ioc 0 t, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n (r*t+w/3) y x ∂μ) ≤ (D₂*s/t)*(r+w/t)^(-(51/100) : ℝ)) :
    (∫ x, ‖(Real.sqrt t/s) • sphereBivector n x (gradS j x)‖^2 ∂heatObservationLaw μ (r*t)) ≤
      chargePotentialObservationConstant*D₁*D₂*(∫ y,g y^2/V y ∂weighted ρ)*r^(-1/50 : ℝ) := by
  let ν := heatObservationLaw μ (r*t)
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n := heatObservationLaw_support μ (r*t)
  obtain ⟨U,hU,hURep,hB⟩ := actual_charge_potential_observed hn h hg hV hVInt hPos hgZero hRatio μ hμ
    hs ht hr hr₁ hD₁ hD₂ hSource hTarget
  have hGr (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : gradS U x = s⁻¹ • gradS j x := by
    have hEq (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : U y = (s⁻¹ • j) y := by
      rw [hURep y hy]
      change _ = s⁻¹*j y
      rw [hjRep y hy]
    rw [gradS_eqOn_round hn hU (hj.const_smul s⁻¹) hEq hx]
    change gradS (s⁻¹ • j) x = _
    exact gradS_const_smul s⁻¹ j x
  have hEq : (∫ x, ‖(Real.sqrt t/s) • sphereBivector n x (gradS j x)‖^2 ∂ν) =
      t*(∫ x, ‖gradS U x‖^2 ∂ν) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact hν.mono fun x hx => by
      change ‖(Real.sqrt t/s) • sphereBivector n x (gradS j x)‖^2 = t*‖gradS U x‖^2
      have hTan : ⟪gradS j x,x⟫_ℝ = 0 := proj_tangent hn hx _
      rw [hGr x hx,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
        sphereBivector_norm_sq_tangent hn hx hTan,div_eq_mul_inv,mul_pow,Real.sq_sqrt ht.le]
      ring
  exact hEq.le.trans hB

end YauGap.Recovery
