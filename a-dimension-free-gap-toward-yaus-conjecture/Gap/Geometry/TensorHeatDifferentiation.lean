module

public import Gap.Geometry.TensorHeatStationarity
public import Gap.Core.Smoothing.Parameters

/-! # Differentiation of genuine compact rotation averages -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

variable {n : ℕ}

theorem rotationHeat_compact_param (hn : 0 < n) (t : NNReal) :
    Smoothing.CompactParam (tensorHeatLaw n hn t) (fun g : TensorRotationGroup n => (g : End n)) := by
  have hC : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  exact ⟨hC.aestronglyMeasurable, range (fun g : TensorRotationGroup n => (g : End n)),
    isCompact_range hC, ae_of_all _ fun g => mem_range_self g⟩

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem rotationHeat_fderiv (hn : 0 < n) (t : NNReal)
    {k : Amb n → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : Amb n) :
    HasFDerivAt (fun y => ∫ g : TensorRotationGroup n, k y (g : End n) ∂tensorHeatLaw n hn t)
      (∫ g : TensorRotationGroup n,
        fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) x := by
  let U := fun y (g : TensorRotationGroup n) => k y (g : End n)
  let μ := tensorHeatLaw n hn t
  have hC : Continuous (Function.uncurry U) :=
    hk.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hD : Continuous (fun p : Amb n × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hD' : Continuous (fun p : Amb n × TensorRotationGroup n =>
      fderiv ℝ (fun y => U y p.2) p.1) :=
    hD.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hSlice (g : TensorRotationGroup n) : Differentiable ℝ (fun y => U y g) :=
    (hk.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hM : μ (univ : Set (TensorRotationGroup n)) ≠ ⊤ := by
    dsimp only [μ]
    rw [measure_univ]
    exact ENNReal.one_ne_top
  have hh := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ)
    (F := U) (x₀ := x) (u := univ) (k := univ) (s := univ) univ_mem
    isCompact_univ MeasurableSet.univ hM Subset.rfl hC.continuousOn
    (fun g _ => (hSlice g).differentiableOn) hD'.continuousOn
  simpa only [Measure.restrict_univ] using hh

theorem rotationHeat_fderiv_integrable (hn : 0 < n) (t : NNReal)
    {k : Amb n → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : Amb n) :
    Integrable (fun g : TensorRotationGroup n => fderiv ℝ (fun y => k y (g : End n)) x)
      (tensorHeatLaw n hn t) := by
  have hD : Continuous (fun p : Amb n × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  exact (rotationHeat_compact_param hn t).integrable
    (hD.comp (continuous_const.prodMk continuous_id))

end

theorem scalarRotationHeat_contDiff (hn : 0 < n) (t : NNReal) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scalarRotationHeat hn t f) :=
  (rotationHeat_compact_param hn t).smooth_integral
    (f := fun x T => f (T x)) (hf.comp (contDiff_snd.clm_apply contDiff_fst))

theorem rotationTensor_contDiff_param {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun p : Amb n × End n =>
      p.2.adjoint * V (p.2 p.1) * p.2) := by
  have ha : ContDiff ℝ ∞ (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.contDiff
  exact ((ha.comp contDiff_snd).mul (hV.comp (contDiff_snd.clm_apply contDiff_fst))).mul contDiff_snd

theorem tensorRotationHeat_contDiff (hn : 0 < n) (t : NNReal) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (tensorRotationHeat hn t V) :=
  (rotationHeat_compact_param hn t).smooth_integral
    (f := fun x T => T.adjoint * V (T x) * T) (rotationTensor_contDiff_param hV)

/-- Natural rotation heat on one-forms, represented by metric dual vectors. -/
def vectorRotationHeat (hn : 0 < n) (t : NNReal) (Y : Amb n → Amb n) (x : Amb n) : Amb n :=
  ∫ g : TensorRotationGroup n, rotateVector g Y x ∂tensorHeatLaw n hn t

theorem rotationVector_contDiff_param {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun p : Amb n × End n => p.2.adjoint (Y (p.2 p.1))) := by
  have ha : ContDiff ℝ ∞ (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.contDiff
  exact (ha.comp contDiff_snd).clm_apply (hY.comp (contDiff_snd.clm_apply contDiff_fst))

theorem vectorRotationHeat_contDiff (hn : 0 < n) (t : NNReal) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (vectorRotationHeat hn t Y) :=
  (rotationHeat_compact_param hn t).smooth_integral
    (f := fun x T => T.adjoint (Y (T x))) (rotationVector_contDiff_param hY)

end YauGap.Geometry
