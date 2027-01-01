module

public import Gap.Recovery.IntegrableNormalHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- Exact disintegration of the transported tensor trace, with the signed
charge on the starting-law endpoint. The spherical integral is unchanged
by the orthogonal change of variables. -/
theorem round_transported_detector_pairing_integrable (hn : 0 < n) {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 < a)
    {Y : Amb n → Amb n} (hY : Measurable Y) {ψ : Amb n → ℝ} (hψ : Measurable ψ)
    {ρ g : Amb n → ℝ} (hρ : Continuous ρ) (hg : Measurable g)
    {A : Amb n → End n} (hA : Continuous A)
    (hAdm : ∀ x,‖x‖ = Real.sqrt n → Admissible x (A x))
    (hψB : ∀ x,‖x‖ = Real.sqrt n → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hI : Integrable (fun x => ρ x*g x) (round n)) :
    let S := tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g)
    (∫ x, ψ x*LinearMap.trace ℝ (Amb n)
      ((fderiv ℝ (radialDetector a) (Y x)).comp (S x)).toLinearMap ∂round n) =
      ∫ y, (ρ y*g y) * (∫ j, transportedDetector a Y ψ A j y ∂tensorHeatLaw n hn t.toNNReal) ∂round n := by
  let ν := tensorHeatLaw n hn t.toNNReal
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t.toNNReal
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let D := fderiv ℝ (radialDetector a) ∘ Y
  let B := complement A
  let PiG := normalChargeTensor ρ A g
  let S := tensorRotationHeat hn t.toNNReal PiG
  let Ξ := fun x (j : TensorRotationGroup n) => ψ x * Hodge.traceCLM n ((D x).comp (rotateTensor j PiG x))
  let Ω := fun y (j : TensorRotationGroup n) => (ρ y*g y) * transportedDetector a Y ψ A j y
  have hD : Measurable D := ((radialDetector_contDiff ha).continuous_fderiv (by simp)).measurable.comp hY
  have hPiG : Measurable PiG := (hρ.measurable.mul hg).smul (continuous_complement hA).measurable
  have hRot : Measurable (fun p : TensorRotationGroup n × Amb n => rotateTensor p.1 PiG p.2) :=
    measurable_rotateTensor_joint hPiG
  have hΞ : Measurable (Function.uncurry Ξ) := by
    change Measurable (fun p : Amb n × TensorRotationGroup n =>
      ψ p.1 * Hodge.traceCLM n ((D p.1).comp (rotateTensor p.2 PiG p.1)))
    exact (hψ.comp measurable_fst).mul ((Hodge.traceCLM n).continuous.measurable.comp
      ((hD.comp measurable_fst).mul (hRot.comp measurable_swap)))
  have hΩEq (j : TensorRotationGroup n) (x : Amb n) : Ω ((j : End n) x) j = Ξ x j := by
    let J := Unitary.linearIsometryEquiv j
    have hx : J.symm ((j : End n) x) = x := J.symm_apply_apply x
    unfold Ω transportedDetector Ξ
    change (ρ ((j : End n) x)*g ((j : End n) x)) *
      (ψ (J.symm ((j : End n) x)) *
        LinearMap.trace ℝ (Amb n) ((D (J.symm ((j : End n) x))).comp
          (rotateTensor j B (J.symm ((j : End n) x)))).toLinearMap) = _
    rw [hx, Hodge.traceCLM_apply]
    have hR : rotateTensor j PiG x = (ρ ((j : End n) x)*g ((j : End n) x)) • rotateTensor j B x := by
      let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
      let L := (C (star j : End n)).comp (C.flip (j : End n))
      change L ((ρ ((j : End n) x)*g ((j : End n) x)) • B ((j : End n) x)) =
        (ρ ((j : End n) x)*g ((j : End n) x)) • L (B ((j : End n) x))
      exact map_smul _ _ _
    rw [hR,ContinuousLinearMap.comp_smul,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
    ring
  have hInv : Continuous (fun p : Amb n × TensorRotationGroup n =>
      (Unitary.linearIsometryEquiv p.2).symm p.1) := by
    have hC : Continuous (fun j : TensorRotationGroup n => (star j : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (hC.comp continuous_snd).clm_apply continuous_fst
  have hΩe : Function.uncurry Ω =
      (Function.uncurry Ξ) ∘ fun p => ((Unitary.linearIsometryEquiv p.2).symm p.1,p.2) := by
    funext p
    let J := Unitary.linearIsometryEquiv p.2
    have hy : (p.2 : End n) (J.symm p.1) = p.1 := J.apply_symm_apply p.1
    exact (congrArg (fun y => Ω y p.2) hy).symm.trans (hΩEq p.2 _)
  have hΩ : Measurable (Function.uncurry Ω) := hΩe.symm ▸ hΞ.comp (hInv.prodMk continuous_snd).measurable
  have hSupport : ∀ᵐ p : Amb n × TensorRotationGroup n ∂(round n).prod ν, ‖p.1‖ = Real.sqrt n :=
    Measure.quasiMeasurePreserving_fst.ae (round_support n)
  let F := fun x => ρ x*g x
  have hFm : Measurable F := hρ.measurable.mul hg
  have hΩB (y : Amb n) (j : TensorRotationGroup n) (hy : ‖y‖ = Real.sqrt n) : ‖Ω y j‖ ≤ ‖F y‖ := by
    have hh := transportedDetector_bounds hn ha (Y := Y) (ψ := ψ) hAdm hψB j hy
    unfold Ω
    rw [norm_mul,Real.norm_of_nonneg hh.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hh.2.1
  have hF' : Integrable (fun p : Amb n × TensorRotationGroup n => F p.1) ((round n).prod ν) :=
    hI.comp_fst ν
  have hIntΩ : Integrable (Function.uncurry Ω) ((round n).prod ν) :=
    hF'.norm.mono' hΩ.aestronglyMeasurable (hSupport.mono fun p hp => hΩB p.1 p.2 hp)
  have hFar (j : TensorRotationGroup n) : Integrable (fun x : Amb n => F ((j : End n) x)) (round n) := by
    let m := measurePreserving_unitary_round j
    exact m.integrable_comp hFm.aestronglyMeasurable |>.mpr hI
  let G := fun (p : Amb n × TensorRotationGroup n) => F ((p.2 : End n) p.1)
  have hG : Measurable G := hFm.comp ((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst).measurable
  have hIntG : Integrable G ((round n).prod ν) := by
    apply (integrable_prod_iff' hG.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hFar,?_⟩
    have hEq (j : TensorRotationGroup n) : (∫ x, ‖G (x,j)‖ ∂round n) = ∫ x,‖F x‖ ∂round n := by
      let m := measurePreserving_unitary_round j
      have he := integral_map (μ := round n) m.measurable.aemeasurable hFm.norm.aestronglyMeasurable
      rw [m.map_eq] at he
      exact he.symm
    simp_rw [hEq]
    exact integrable_const _
  have hIntΞ : Integrable (Function.uncurry Ξ) ((round n).prod ν) :=
    hIntG.norm.mono' hΞ.aestronglyMeasurable (hSupport.mono fun p hp => by
      change ‖Ξ p.1 p.2‖ ≤ ‖F ((p.2 : End n) p.1)‖
      rw [← hΩEq]
      exact hΩB _ _ ((Unitary.norm_map p.2 p.1).trans hp))
  have hnOrbit (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      Integrable (fun j => rotateTensor j PiG x) ν := by
    have hOrb := integrable_round_heat_orbit hn ht hFm hI hx
    apply hOrb.norm.mono' (hRot.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply ae_of_all
    intro j
    have hy : ‖(j : End n) x‖ = Real.sqrt n := (Unitary.norm_map j x).trans hx
    apply le_of_sq_le_sq _ (norm_nonneg _)
    refine (round_opNorm_sq_le_hsSq _).trans ?_
    change hsSq (rotateTensor j PiG x) ≤ _
    rw [hsSq_rotateTensor]
    change hsSq ((ρ ((j : End n) x)*g ((j : End n) x)) • complement A ((j : End n) x)) ≤ _
    rw [hsSq,map_smul,norm_smul,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (complement_hsSq_le_one hn hy (hAdm _ hy))
  have hPoint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ψ x * LinearMap.trace ℝ (Amb n) ((D x).comp (S x)).toLinearMap =
        ∫ j, Ξ x j ∂ν := by
    let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
    let L := (Hodge.traceCLM n).comp (C (D x))
    rw [← Hodge.traceCLM_apply]
    change ψ x * L (∫ j, rotateTensor j PiG x ∂ν) = _
    rw [← L.integral_comp_comm (hnOrbit x hx),← integral_const_mul]
    rfl
  change (∫ x, ψ x * LinearMap.trace ℝ (Amb n) ((D x).comp (S x)).toLinearMap ∂round n) = _
  rw [integral_congr_ae ((round_support n).mono hPoint)]
  rw [integral_integral_swap hIntΞ]
  have hSwap (j : TensorRotationGroup n) : (∫ x, Ξ x j ∂round n) = ∫ y, Ω y j ∂round n := by
    let G := measurePreserving_unitary_round j
    have hj : Measurable (fun y => Ω y j) :=
      hΩ.comp (measurable_id.prodMk (measurable_const (a := j)))
    have he := integral_map (μ := round n) G.measurable.aemeasurable hj.aestronglyMeasurable
    rw [G.map_eq] at he
    simpa only [← hΩEq] using he.symm
  simp_rw [hSwap]
  rw [← integral_integral_swap hIntΩ]
  simp_rw [Ω, integral_const_mul]
  rfl

end YauGap.Recovery
