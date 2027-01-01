module

public import Gap.Geometry.TensorHeatDivergence
public import Gap.Geometry.HeatTraceKernel

/-! # Time composition of the genuine tensor rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace MeasureTheory Matrix.Norms.L2Operator

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorHeatLaw_zero (hn : 0 < n) :
    tensorHeatLaw n hn 0 = Measure.dirac (1 : TensorRotationGroup n) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let Hn : 0 < (n : ℝ) := by exact_mod_cast hn
  apply rotation_probability_eq_of_moments b
  intro k
  change (∫ g, rotationMomentRepresentation b k g ∂(rotationHeatProbability b n Hn 0 :
      Measure (TensorRotationGroup n))) = _
  rw [rotationHeatProbability_moment]
  simp

@[simp] theorem tensorRotationHeat_zero (hn : 0 < n) (V : Amb n → End n) :
    tensorRotationHeat hn 0 V = V := by
  funext x
  unfold tensorRotationHeat
  rw [tensorHeatLaw_zero hn, integral_dirac]
  simp [rotateTensor]

theorem tensorRotationHeat_continuous (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) :
    Continuous (tensorRotationHeat hn t V) := by
  have ha : Continuous (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous
  apply (rotationHeat_compact_param hn t).continuous_integral
    (f := fun x T => T.adjoint * V (T x) * T)
  exact ((ha.comp continuous_snd).mul (hV.comp (continuous_snd.clm_apply continuous_fst))).mul continuous_snd

theorem rotateTensor_comp (g h : TensorRotationGroup n) (V : Amb n → End n) (x : Amb n) :
    rotateTensor g (rotateTensor h V) x = rotateTensor (h*g) V x := by
  simp only [rotateTensor, Submonoid.coe_mul, star_mul]
  have he : (((h : End n) * (g : End n)) x) = (h : End n) ((g : End n) x) := rfl
  rw [he]
  simp only [mul_assoc]

/-- Time addition comes from the measure convolution and the natural group
action by pullback. -/
theorem tensorRotationHeat_semigroup (hn : 0 < n) (s t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (x : Amb n) :
    tensorRotationHeat hn (s+t) V x = tensorRotationHeat hn t (tensorRotationHeat hn s V) x := by
  let μ := tensorHeatLaw n hn s
  let ν := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn s
  let : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let : SFinite μ := inferInstance
  let : SFinite ν := inferInstance
  have he : tensorHeatLaw n hn (s+t) = μ ∗ₘ ν := rotationHeatProbability_convolution
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) s t
  have hi : Integrable (fun g : TensorRotationGroup n => rotateTensor g V x)
      (μ ∗ₘ ν) := by
    rw [← he]
    exact rotateTensor_integrable hn (s+t) hV x
  unfold tensorRotationHeat
  rw [he, integral_mconv hi]
  let F := fun p : TensorRotationGroup n × TensorRotationGroup n => rotateTensor (p.1*p.2) V x
  have hF : Continuous F := (continuous_rotateTensor hV x).comp continuous_mul
  have hFn : Integrable F (μ.prod ν) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ h, ∫ g, F (h,g) ∂ν ∂μ) = _
  rw [integral_integral_swap hFn]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L : End n →L[ℝ] End n :=
    (C (star g : End n)).comp (C.flip (g : End n))
  change (∫ h, rotateTensor (h*g) V x ∂μ) = L (∫ h, rotateTensor h V ((g : End n) x) ∂μ)
  rw [← L.integral_comp_comm (rotateTensor_integrable hn s hV ((g : End n) x))]
  apply integral_congr_ae
  exact ae_of_all _ fun h => (rotateTensor_comp g h V x).symm

end YauGap.Geometry
