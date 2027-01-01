module

public import Gap.Endpoint.DyadicProductPairing
public import Gap.Endpoint.CoefficientPairError

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Geometry Moving Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n}
  {I : Finset ℕ} {T : ℝ}

/-- Replacing the approximating coefficient in the literal (P:24)
test costs the original (P:21) error. The stress and scaled round
terms retain their own physical measures. -/
theorem dyadic_coefficient_pair_error (pair : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a) {s B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (F : DyadicExteriorFamily n I T)
    (S : Set (Amb n × (ℕ × ℝ))) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂round n, dyadicLogTime I T {t : ℕ × ℝ | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂(round n).prod (dyadicLogTime I T), z ∉ S → F.form z=0)
    (e : Amb n × (ℕ × ℝ) → ℝ) (he : Measurable e)
    (Y : Amb n × (ℕ × ℝ) → Amb n) (hY : MemLp Y 2 ((round n).prod (dyadicLogTime I T)))
    (hCost : (∫⁻ z,ENNReal.ofReal ((e z)^2) ∂(responseGradientLaw ρ A s a).prod
      (dyadicLogTime I T)) ≤ ENNReal.ofReal B) :
    let G z := F.form z+e z • Y z
    (|(∫ z,⟪A z.1 (gradS a z.1),G z⟫_ℝ ∂(weighted ρ).prod (dyadicLogTime I T)) -
      (∑ i ∈ I,∫ t,mixedStressPair (weighted ρ) A a (F.formSlice (i,t)) ∂logTime T)| ≤
      Real.sqrt B * Real.sqrt (∫ z,⟪A z.1 (Y z),Y z⟫_ℝ ∂(weighted ρ).prod (dyadicLogTime I T))) ∧
    (|s*(∫ z,⟪gradS a z.1,G z⟫_ℝ ∂(round n).prod (dyadicLogTime I T)) -
      s*(∑ i ∈ I,∫ t,mixedRoundPair a (F.formSlice (i,t)) ∂logTime T)| ≤
      Real.sqrt B*Real.sqrt (s*(∫ z,‖Y z‖^2 ∂(round n).prod (dyadicLogTime I T)))) := by
  let ν := dyadicLogTime I T
  let τ := weighted ρ
  let vol := round n
  let Av (z : Amb n × (ℕ × ℝ)) := A z.1 (gradS a z.1)
  let Rv (z : Amb n × (ℕ × ℝ)) := gradS a z.1
  let G z := F.form z+e z • Y z
  obtain ⟨hAInt,hAId⟩ := dyadic_stress_product_pairing pair ha F.formLp S hS hO hSupp F.formSlice F.formRep
  have hg : MemLp (gradS a) 2 vol := memLp_roundSupport (round_support n) (contDiff_gradS ha).continuous
  obtain ⟨hRInt,hRId⟩ := dyadic_product_pairing vol I T F.formLp S hS hO hSupp hg
    (fun t => ⇑(F.formSlice t)) F.formRep
  obtain ⟨hAE,hRE,hAsq,hRsq⟩ := response_coefficient_pair_error ν pair ha hs e he Y hY hB hCost
  have hAeq :
      (∫ z,⟪Av z,G z⟫_ℝ ∂τ.prod ν) =
        (∫ z,⟪Av z,F.form z⟫_ℝ ∂τ.prod ν) + ∫ z,e z*⟪Av z,Y z⟫_ℝ ∂τ.prod ν := by
    rw [← integral_add hAInt hAE]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      change ⟪Av z,G z⟫_ℝ = _
      simp only [G,inner_add_right,real_inner_smul_right,Av])
  have hREq :
      s*(∫ z,⟪Rv z,G z⟫_ℝ ∂vol.prod ν) =
        s*(∫ z,⟪Rv z,F.form z⟫_ℝ ∂vol.prod ν) + ∫ z,s*e z*⟪Rv z,Y z⟫_ℝ ∂vol.prod ν := by
    simp only [← integral_const_mul]
    rw [← integral_add (hRInt.const_mul s) hRE]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      change s*⟪Rv z,G z⟫_ℝ = _
      simp only [G,inner_add_right,real_inner_smul_right]
      ring)
  constructor
  · change |(∫ z,⟪Av z,G z⟫_ℝ ∂τ.prod ν)-_| ≤ _
    rw [hAeq,hAId,add_sub_cancel_left]
    exact hAsq
  · change |s*(∫ z,⟪Rv z,G z⟫_ℝ ∂vol.prod ν)-_| ≤ _
    rw [hREq,hRId]
    unfold mixedRoundPair
    rw [add_sub_cancel_left]
    exact hRsq

end YauGap.Endpoint
