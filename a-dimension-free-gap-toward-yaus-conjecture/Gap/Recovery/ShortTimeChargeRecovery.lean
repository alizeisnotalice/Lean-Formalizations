module

public import Gap.Recovery.ChargeShortTimeIdentity
public import Gap.Recovery.HeatedFieldApproximation
public import Gap.Recovery.RecoveryProbability
public import Gap.Recovery.ChargeClippedIntegral

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

/-- A single-time probability bound toward (M:35), on the true observation
laws at two consecutive heat times. The annular error is represented by the
smooth primitive increment, whose gradient agrees with the actual annular
integral on the sphere. -/
theorem actual_short_time_field_probability (hn : 0 < n)
    {F f β : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hf : ContDiff ℝ ∞ f) (hβ : ContDiff ℝ ∞ β)
    (J : ℝ → Amb n → ℝ) (hJ : ∀ w, ContDiff ℝ ∞ (J w))
    (hRep : ∀ w > 0, ∀ x, ‖x‖ = Real.sqrt n → J w x = Endpoint.roundHeatPrimitive n w F x)
    (hDiff : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x, ‖x‖ = Real.sqrt n →
      gradS (J b) x-gradS (J a) x = gradS (fun y => ∫ w in a..b, heatApply (kernel n) w F y) x)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {t q s K D γ η : ℝ} (ht : 0 < t) (hq : 0 < q) (hK : 0 < K) (hη : 0 < η)
    (hD : 0 ≤ D) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hDens : ∀ l > 0, l ≤ 2*q → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-γ)) :
    let z := fun x => (Real.sqrt t/s) • sphereBivector n x (gradS (J t) x)
    let y₀ := fun x => Real.sqrt t • sphereBivector n x (gradS f x) - z x
    let Y := fun x => β x • radialDetector K (y₀ x)
    let A := fun x => (Real.sqrt t/s) • sphereBivector n x (gradS (J (t+q)) x-gradS (J t) x)
    let H := fun x => Real.sqrt t • sphereBivector n x (gradS f x) -
      (Real.sqrt t/s) • sphereBivector n x (gradS (J q) x)
    let ν := heatObservationLaw μ q
    ν.real {x | η < ‖H x‖} ≤ ν.real {x | y₀ x ≠ Y x} +
      (9/η^2)*((2+2/(1-(2:ℝ)^(-((1-γ)/2)))^2)*D*q^(1-γ)*
        (∫ x, fixedSpaceGradientEnergy Y x ∂round n)+(∫ x,‖A x‖^2 ∂ν)) +
        (3/η)*(∫ x, ‖Y x+z x‖ ∂heatObservationLaw μ (q+q)) := by
  let α := Real.sqrt t/s
  let z := fun x => α • sphereBivector n x (gradS (J t) x)
  let y₀ := fun x => Real.sqrt t • sphereBivector n x (gradS f x) - z x
  let Y := fun x => β x • radialDetector K (y₀ x)
  let A := fun x => α • sphereBivector n x (gradS (J (t+q)) x-gradS (J t) x)
  let H := fun x => Real.sqrt t • sphereBivector n x (gradS f x) - α • sphereBivector n x (gradS (J q) x)
  let ν := heatObservationLaw μ q
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hq
  have hν := heatObservationLaw_support μ q
  let E := fixedSpaceHeat n q (fun x => Y x+z x)
  let R := fun x => Y x-fixedSpaceHeat n q Y x
  have hΦ {G : Amb n → Amb n} (hG : ContDiff ℝ ∞ G) :
      ContDiff ℝ ∞ (fun x => sphereBivector n x (G x)) := by
    let L : Amb n →L[ℝ] Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n :=
      ((Real.sqrt 2)⁻¹ •
        (TensorProduct.mkL ℝ (Amb n) (Amb n) - (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)).comp
          ((Real.sqrt (n : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Amb n))
    change ContDiff ℝ ∞ (fun x => L x (G x))
    exact L.contDiff.clm_apply hG
  have hz : ContDiff ℝ ∞ z := (hΦ (contDiff_gradS (hJ t))).const_smul α
  have hy : ContDiff ℝ ∞ y₀ := ((hΦ (contDiff_gradS hf)).const_smul (Real.sqrt t)).sub hz
  have hY : ContDiff ℝ ∞ Y := hβ.smul ((radialDetector_contDiff hK).comp hy)
  have hA : Continuous A := ((hΦ ((contDiff_gradS (hJ (t+q))).sub (contDiff_gradS (hJ t)))).const_smul α).continuous
  have hR : Continuous R := hY.continuous.sub (fixedSpaceHeat_continuous hn hq hY.continuous)
  have hE : Continuous E := fixedSpaceHeat_continuous hn hq (hY.continuous.add hz.continuous)
  have hAdd (x : Amb n) : E x = fixedSpaceHeat n q Y x + fixedSpaceHeat n q z x := by
    have hk := (kernel_slice hn hq x).continuous
    have hI₁ := (Smoothing.round_param n).integrable (hk.smul hY.continuous)
    have hI₂ := (Smoothing.round_param n).integrable (hk.smul hz.continuous)
    unfold E fixedSpaceHeat
    simp_rw [smul_add]
    exact integral_add hI₁ hI₂
  have hId : ∀ᵐ x ∂ν, H x = y₀ x-Y x + R x + E x-A x := by
    filter_upwards [hν] with x hx
    have hm := actual_short_time_bivector_identity hn (f := f) hF J hJ hRep hDiff (s := s) ht hq hx
    dsimp only at hm
    change H x = y₀ x + fixedSpaceHeat n q z x -
      α • sphereBivector n x (gradS (fun a => ∫ w in t..t+q, heatApply (kernel n) w F a) x) at hm
    rw [← hDiff t (t+q) ht (le_add_of_nonneg_right hq.le) x hx] at hm
    rw [hm,hAdd]
    unfold R A
    abel
  have hAgree : ∀ᵐ x ∂ν, x ∉ {x | y₀ x ≠ Y x} → y₀ x = Y x :=
    Eventually.of_forall fun x hx => not_not.mp hx
  have hP := short_time_probability_bound ν hId hAgree hη
    ((memLp_roundSupport hν (hR.norm.pow 2)).integrable (by norm_num))
    ((memLp_roundSupport hν (hA.norm.pow 2)).integrable (by norm_num))
    ((memLp_roundSupport hν hE.norm).integrable (by norm_num))
  have hRM := fixedSpaceHeat_observed_differenceSq_le hn μ hμ hY hD hγ₀ hγ₁ hq hDens
  have hEM := fixedSpaceHeat_observed_norm_le hn μ hμ hq hq (hY.continuous.add hz.continuous)
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left hRM (∫ x,‖A x‖^2 ∂ν))
    (show 0 ≤ 9/η^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hEM (show 0 ≤ 3/η by positivity)
  exact hP.trans (add_le_add (add_le_add_right h₁ (ν.real {x | y₀ x ≠ Y x})) h₂)

end YauGap.Recovery
