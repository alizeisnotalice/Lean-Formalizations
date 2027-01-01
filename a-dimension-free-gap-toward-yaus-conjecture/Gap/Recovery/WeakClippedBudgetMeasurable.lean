module

public import Gap.Recovery.WeakRecoveryClippedJets

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving Heat Endpoint InnerProductSpace TensorProduct
open scoped ContDiff Topology ENNReal TensorProduct InnerProductSpace

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakClippedCostMeasurableSpace : MeasurableSpace (FixedBivectors n) := borel _
local instance weakClippedCostBorelSpace : BorelSpace (FixedBivectors n) := ⟨rfl⟩

namespace RecoveryGradientList

variable {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

def weakClippedMassCost (J : L.WeakRecoveryJets hn g) (β : ι → ℝ → Amb n → ℝ)
    (h : ℝ) (i : ι) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L.s/t)*(∫ x,‖weakClippedField J β h (i,t,0,x)‖^2 ∂round n))

def weakClippedEnergy (J : L.WeakRecoveryJets hn g) (β : ι → ℝ → Amb n → ℝ)
    (dβ : ι → ℝ → Amb n → Amb n) (h : ℝ) (i : ι) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (L.s*(∫ x,∑ j,‖weakClippedDerivative J β dβ h i t x j‖^2 ∂round n))

theorem weakClippedMassCost_measurable (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} (hβ : ∀ i,Measurable (Function.uncurry (β i)))
    {h : ℝ} (hh : 0 < h) (i : ι) : Measurable (weakClippedMassCost J β h i) := by
  have hp : Measurable (fun p : ℝ × Amb n => weakClippedField J β h (i,p.1,0,p.2)) :=
    (weakClippedField_measurable J hβ hh).comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  exact ((measurable_const.div measurable_id).mul
    (hp.norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable).ennreal_ofReal

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakInitialDerivative_measurable (J : L.WeakRecoveryJets hn g) (i : ι) (j : Fin (n+2)) :
    Measurable (fun p : ℝ × Amb n => weakInitialDerivative J i p.1 p.2 j) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ j
  let D : ℝ × Amb n → Amb n := fun p => weakInitialValue J i p.1 p.2
  let H : ℝ × Amb n → End n := fun p => weakInitialHess J i p.1 p.2
  let φ := fun p : ℝ × Amb n => ((p.1,p.1),p.2)
  have hφ : Measurable φ := (measurable_fst.prodMk measurable_fst).prodMk measurable_snd
  have hD : Measurable D :=
    ((contDiff_gradS (L.f_smooth i)).continuous.measurable.comp measurable_snd).sub
      ((measurable_const (a := L.s⁻¹)).smul ((J.grad_measurable i).comp hφ))
  have hH : Measurable H :=
    ((contDiff_roundHess (L.f_smooth i)).continuous.measurable.comp measurable_snd).sub
      ((measurable_const (a := L.s⁻¹)).smul ((J.hess_measurable i).comp hφ))
  have hC : Continuous (fun p : Amb n × Amb n => sphereBivector n p.1 p.2) :=
    sphereBivector_continuous continuous_fst continuous_snd
  have hCe : Continuous (fun T : End n => T e) := (ContinuousLinearMap.apply ℝ (Amb n) e).continuous
  have hP : Continuous (fun x : Amb n => proj x e) := continuous_proj.clm_apply continuous_const
  exact (Real.continuous_sqrt.measurable.comp measurable_fst).smul
    ((hC.measurable.comp (measurable_snd.prodMk (hCe.measurable.comp hH))).add
      (hC.measurable.comp ((hP.measurable.comp measurable_snd).prodMk hD)))

theorem weakClippedDerivative_measurable (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} {dβ : ι → ℝ → Amb n → Amb n}
    (hβ : ∀ i,Measurable (Function.uncurry (β i)))
    (hdβ : ∀ i,Measurable (Function.uncurry (dβ i)))
    {h : ℝ} (hh : 0 < h) (i : ι) (j : Fin (n+2)) :
    Measurable (fun p : ℝ × Amb n => weakClippedDerivative J β dβ h i p.1 p.2 j) := by
  let K := h^(-1/16 : ℝ)
  let v := fun p : ℝ × Amb n => weakInitialLocalField J (i,p.1,0,p.2)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ j
  have hv : Measurable v := (weakInitialLocalField_measurable J).comp
    (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hs : ContDiff ℝ ∞ (radialDetector K : FixedBivectors n → FixedBivectors n) :=
    radialDetector_contDiff (Real.rpow_pos_of_pos hh (-1/16 : ℝ))
  have hD : Measurable (fun p : ℝ × Amb n => fderiv ℝ (radialDetector K) (v p)) :=
    (hs.continuous_fderiv (by simp)).measurable.comp hv
  have hApply : Continuous (fun p : (FixedBivectors n →L[ℝ] FixedBivectors n) × FixedBivectors n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hA := hApply.measurable.comp (hD.prodMk (weakInitialDerivative_measurable J i j))
  have hE : Continuous (fun x : Amb n => ⟪x,e⟫_ℝ) := continuous_id.inner continuous_const
  have hB := (hE.measurable.comp (hdβ i)).smul (hs.continuous.measurable.comp hv)
  exact ((hβ i).smul hA).add hB

theorem weakClippedEnergy_measurable (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} {dβ : ι → ℝ → Amb n → Amb n}
    (hβ : ∀ i,Measurable (Function.uncurry (β i)))
    (hdβ : ∀ i,Measurable (Function.uncurry (dβ i)))
    {h : ℝ} (hh : 0 < h) (i : ι) : Measurable (weakClippedEnergy J β dβ h i) := by
  have hQ : Measurable (fun p : ℝ × Amb n => ∑ j,‖weakClippedDerivative J β dβ h i p.1 p.2 j‖^2) :=
    Finset.measurable_sum _ fun j _ => (weakClippedDerivative_measurable J hβ hdβ hh i j).norm.pow_const (2:ℕ)
  exact (hQ.stronglyMeasurable.integral_prod_right'.measurable.const_mul L.s).ennreal_ofReal

end RecoveryGradientList

end YauGap.Recovery
