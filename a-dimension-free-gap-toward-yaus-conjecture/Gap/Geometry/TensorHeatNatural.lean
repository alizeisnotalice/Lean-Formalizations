module

public import Gap.Geometry.TensorHeatDifferentiation

/-! # Gradient, Hessian and divergence covariance for actual rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

variable {n : ℕ}

theorem gradient_rotateScalar (g : TensorRotationGroup n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradient (fun y => f ((g : End n) y)) x = (star g : End n) (gradient f ((g : End n) x)) := by
  let G := Unitary.linearIsometryEquiv g
  have hF := (hf.differentiable (by simp) (G x)).hasGradientAt.hasFDerivAt
  have hD := hF.comp x ((g : End n).hasFDerivAt)
  have he : ((toDual ℝ (Amb n)) (gradient f (G x))).comp (g : End n) =
      (toDual ℝ (Amb n)) (G.symm (gradient f (G x))) := by
    apply ContinuousLinearMap.ext
    intro u
    change ⟪gradient f (G x),G u⟫_ℝ = ⟪G.symm (gradient f (G x)),u⟫_ℝ
    simpa only [G.apply_symm_apply] using G.inner_map_map (G.symm (gradient f (G x))) u
  rw [he] at hD
  exact (hasGradientAt_iff_hasFDerivAt.mpr hD).gradient

theorem gradS_rotateScalar (g : TensorRotationGroup n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradS (fun y => f ((g : End n) y)) x = rotateVector g (gradS f) x := by
  let G := Unitary.linearIsometryEquiv g
  unfold gradS
  rw [gradient_rotateScalar g hf]
  have hh := proj_rotate (star g) (G x) (gradient f (G x))
  change proj (G.symm (G x)) (G.symm (gradient f (G x))) =
    G.symm (proj (G x) (gradient f (G x))) at hh
  rw [G.symm_apply_apply] at hh
  exact hh

theorem gradS_rotationHeat (hn : 0 < n) (t : NNReal)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradS (scalarRotationHeat hn t f) x = vectorRotationHeat hn t (gradS f) x := by
  let L : (Amb n →L[ℝ] ℝ) →L[ℝ] Amb n :=
    (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let k := fun x (T : End n) => f (T x)
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := hf.comp (contDiff_snd.clm_apply contDiff_fst)
  have hD := rotationHeat_fderiv hn t hk x
  have hI := rotationHeat_fderiv_integrable hn t hk x
  change HasFDerivAt (scalarRotationHeat hn t f)
    (∫ g : TensorRotationGroup n, fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) x at hD
  unfold gradS gradient
  rw [hD.fderiv]
  change L (∫ g : TensorRotationGroup n,
    fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) = _
  rw [← L.integral_comp_comm hI]
  apply integral_congr_ae
  exact ae_of_all _ fun g => gradS_rotateScalar g hf x

theorem covD_rotationHeat (hn : 0 < n) (t : NNReal)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    covD (vectorRotationHeat hn t Y) x = tensorRotationHeat hn t (covD Y) x := by
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L : End n →L[ℝ] End n := (C (proj x)).comp (C.flip (proj x))
  let k := fun x (T : End n) => T.adjoint (Y (T x))
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationVector_contDiff_param hY
  have hD := rotationHeat_fderiv hn t hk x
  have hI := rotationHeat_fderiv_integrable hn t hk x
  change HasFDerivAt (vectorRotationHeat hn t Y)
    (∫ g : TensorRotationGroup n, fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) x at hD
  unfold covD
  rw [hD.fderiv]
  change L (∫ g : TensorRotationGroup n,
    fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) = _
  rw [← L.integral_comp_comm hI]
  apply integral_congr_ae
  exact ae_of_all _ fun g => covD_rotateVector g hY x

theorem hessS_rotationHeat (hn : 0 < n) (t : NNReal)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    hessS (scalarRotationHeat hn t f) x = tensorRotationHeat hn t (hessS f) x := by
  unfold hessS
  rw [funext (gradS_rotationHeat hn t hf), covD_rotationHeat hn t (contDiff_gradS hf)]

theorem lapS_rotationHeat (hn : 0 < n) (t : NNReal)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    lapS (scalarRotationHeat hn t f) x = scalarRotationHeat hn t (lapS f) x := by
  have hs : Continuous (hessS f) := (contDiff_covD (contDiff_gradS hf)).continuous
  change LinearMap.trace ℝ (Amb n) (hessS (scalarRotationHeat hn t f) x).toLinearMap = _
  rw [hessS_rotationHeat hn t hf, tensorRotationHeat_trace hn t hs]
  rfl

end YauGap.Geometry
