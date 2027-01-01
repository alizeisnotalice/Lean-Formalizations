module

public import Gap.Geometry.TensorHeatCovariance

/-! # Stationarity of tensors under the actual rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

variable {n : ℕ}

/-- The volume-density tensor is distributionally divergence free against
every smooth spherical tangent field. -/
def StationaryRoundTensor (V : Amb n → End n) : Prop :=
  ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
    (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0) →
    ∫ x, stressDivTest V Y x ∂round n = 0

private theorem continuous_stressDivTest_geometry {V : Amb n → End n} (hV : Continuous V)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (stressDivTest V Y) := by
  let C : End n →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)
  have h := (hY.fderiv_right (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuous
  exact (LinearMap.continuous_of_finiteDimensional C).comp (hV.mul h)

theorem rotateVector_star_cancel (g : TensorRotationGroup n) (Y : Amb n → Amb n) :
    rotateVector g (rotateVector (star g) Y) = Y := by
  funext x
  let G := Unitary.linearIsometryEquiv g
  unfold rotateVector
  have hh : star ((star g : TensorRotationGroup n) : End n) = (g : End n) :=
    congrArg (fun h : TensorRotationGroup n => (h : End n)) (star_star g)
  rw [hh]
  change G.symm (G (Y (G.symm (G x)))) = Y x
  simp only [G.symm_apply_apply]

theorem rotateTensor_stationary (g : TensorRotationGroup n) {V : Amb n → End n}
    (hV : Continuous V) (hStat : StationaryRoundTensor V) :
    StationaryRoundTensor (rotateTensor g V) := by
  intro Y hY hTan
  let W := rotateVector (star g) Y
  have hW : ContDiff ℝ ∞ W := contDiff_rotateVector (star g) hY
  have hWT : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0 :=
    fun x hx => tangent_rotateVector (star g) hTan hx
  have hEq : stressDivTest (rotateTensor g V) Y = fun x =>
      stressDivTest V W ((g : End n) x) := by
    funext x
    exact (congrArg (fun Z => stressDivTest (rotateTensor g V) Z x)
      (rotateVector_star_cancel g Y)).symm.trans (stressDivTest_rotate g V hW x)
  rw [hEq]
  have hM := measurePreserving_unitary_round g
  have hI := integral_map (μ := round n) hM.measurable.aemeasurable
    (continuous_stressDivTest_geometry hV hW).aestronglyMeasurable
  rw [hM.map_eq, hStat W hW hWT] at hI
  exact hI.symm

theorem tensorRotationHeat_stressDivTest (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (Y : Amb n → Amb n) (x : Amb n) :
    stressDivTest (tensorRotationHeat hn t V) Y x =
      ∫ g : TensorRotationGroup n, stressDivTest (rotateTensor g V) Y x ∂tensorHeatLaw n hn t := by
  let b := fderiv ℝ Y x
  let m : End n →ₗ[ℝ] End n :=
    { toFun := fun T => T * b
      map_add' := fun T U => add_mul T U b
      map_smul' := by intro c T; ext1 y; rfl }
  let L := ((LinearMap.trace ℝ (Amb n)).comp
    ((ContinuousLinearMap.coeLM ℝ).comp m)).toContinuousLinearMap
  change L (∫ g, rotateTensor g V x ∂tensorHeatLaw n hn t) =
    ∫ g, L (rotateTensor g V x) ∂tensorHeatLaw n hn t
  exact (L.integral_comp_comm (rotateTensor_integrable hn t hV x)).symm

theorem continuous_rotateTensor_joint {V : Amb n → End n} (hV : Continuous V) :
    Continuous (fun p : TensorRotationGroup n × Amb n => rotateTensor p.1 V p.2) := by
  have hG : Continuous (fun p : TensorRotationGroup n × Amb n => (p.1 : End n)) :=
    continuous_subtypeVal.comp continuous_fst
  have hGx : Continuous (fun p : TensorRotationGroup n × Amb n => (p.1 : End n) p.2) :=
    hG.clm_apply continuous_snd
  have hS : Continuous (fun p : TensorRotationGroup n × Amb n => (star p.1 : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  exact (hS.mul (hV.comp hGx)).mul hG

theorem tensorRotationHeat_stationary (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (hStat : StationaryRoundTensor V) :
    StationaryRoundTensor (tensorRotationHeat hn t V) := by
  intro Y hY hTan
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let f := fun p : Amb n × TensorRotationGroup n => stressDivTest (rotateTensor p.2 V) Y p.1
  let C : End n →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)
  have hDiff := (hY.fderiv_right (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuous
  have hf : Continuous f := (LinearMap.continuous_of_finiteDimensional C).comp
    (((continuous_rotateTensor_joint hV).comp continuous_swap).mul (hDiff.comp continuous_fst))
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod μ, p ∈ S ×ˢ (univ : Set (TensorRotationGroup n)) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod MeasurableSet.univ)).mpr
      ((round_support n).mono fun x hx => ae_of_all _ fun g => ⟨mem_sphere_zero_iff_norm.mpr hx, mem_univ g⟩)
  have hi := hf.continuousOn.integrableOn_compact (μ := (round n).prod μ)
    (hS.prod isCompact_univ)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem he] at hi
  simp_rw [tensorRotationHeat_stressDivTest hn t hV Y]
  change (∫ x, ∫ g, f (x,g) ∂μ ∂round n) = _
  rw [integral_integral_swap hi]
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun g => rotateTensor_stationary g hV hStat Y hY hTan

end YauGap.Geometry
