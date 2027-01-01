module

public import Gap.Geometry.TensorHeatNatural

/-! # Covariant divergence commutes with the genuine rotation semigroup -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

variable {n : ℕ}

theorem divTensor_inner_frozen_vector {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (x u : Amb n) :
    ⟪divTensor V x,u⟫_ℝ = divS (fun y => V y (proj x u)) x := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P := proj x
  let D := fderiv ℝ V x
  have hD := fderiv_clm_apply (hV.differentiable (by simp) x)
    (differentiableAt_const (c := P u) : DifferentiableAt ℝ (fun _ : Amb n => P u) x)
  have hh : fderiv ℝ (fun y => V y (P u)) x = D.flip (P u) := by
    have hz : fderiv ℝ (fun _ : Amb n => P u) x = 0 :=
      congrFun (fderiv_const (𝕜 := ℝ) (E := Amb n) (P u)) x
    rw [hD, hz, ContinuousLinearMap.comp_zero, zero_add]
  unfold divS covD divTensor
  rw [sum_inner, hh, trace_in_orthonormal_basis b]
  apply Finset.sum_congr rfl
  intro i hi
  change ⟪P ((D (P (b i))).adjoint (P (b i))), u⟫_ℝ =
    ⟪b i, P ((D (P (b i))) (P u))⟫_ℝ
  rw [proj_inner_swap, ContinuousLinearMap.adjoint_inner_left, proj_inner_swap]

theorem divS_rotateVector (g : TensorRotationGroup n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    divS (rotateVector g Y) x = divS Y ((g : End n) x) := by
  unfold divS
  rw [covD_rotateVector g hY, rotateTensor_trace]

theorem divTensor_rotate (g : TensorRotationGroup n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    divTensor (rotateTensor g V) x = rotateVector g (divTensor V) x := by
  let G := Unitary.linearIsometryEquiv g
  apply ext_inner_right ℝ
  intro u
  have hS : ContDiff ℝ ∞ (rotateTensor g V) :=
    (rotationTensor_contDiff_param hV).comp (contDiff_id.prodMk contDiff_const)
  rw [divTensor_inner_frozen_vector hS]
  let Y := fun z => V z (proj (G x) (G u))
  have hY : ContDiff ℝ ∞ Y := hV.clm_apply contDiff_const
  have he : (fun y => rotateTensor g V y (proj x u)) = rotateVector g Y := by
    funext y
    rw [rotateTensor_apply]
    change G.symm (V (G y) (G (proj x u))) = G.symm (V (G y) (proj (G x) (G u)))
    exact congrArg (fun w => G.symm (V (G y) w)) (proj_rotate g x u).symm
  rw [he, divS_rotateVector g hY]
  change divS (fun y => V y (proj (G x) (G u))) (G x) = _
  rw [← divTensor_inner_frozen_vector hV]
  change ⟪divTensor V (G x), G u⟫_ℝ = ⟪G.symm (divTensor V (G x)),u⟫_ℝ
  simpa only [G.apply_symm_apply] using G.inner_map_map (G.symm (divTensor V (G x))) u

/-- The linear contraction of a differentiated endomorphism field in its
covariant derivative slot and first tensor slot. -/
def divTensorPost (x : Amb n) : (Amb n →L[ℝ] End n) →L[ℝ] Amb n :=
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let J := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv
  ∑ i, (proj x).comp ((ContinuousLinearMap.apply ℝ (Amb n) (proj x (b i))).comp
    (J.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ (End n) (proj x (b i)))))

theorem divTensor_eq_post (V : Amb n → End n) (x : Amb n) :
    divTensor V x = divTensorPost x (fderiv ℝ V x) := by
  let e := ContinuousLinearMap.apply ℝ (Amb n) (fderiv ℝ V x)
  change divTensor V x = e (divTensorPost x)
  rw [divTensorPost, map_sum]
  rfl

theorem divTensor_rotationHeat (hn : 0 < n) (t : NNReal) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    divTensor (tensorRotationHeat hn t V) x = vectorRotationHeat hn t (divTensor V) x := by
  let k := fun x (T : End n) => T.adjoint * V (T x) * T
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationTensor_contDiff_param hV
  have hD := rotationHeat_fderiv hn t hk x
  have hI := rotationHeat_fderiv_integrable hn t hk x
  change HasFDerivAt (tensorRotationHeat hn t V)
    (∫ g : TensorRotationGroup n, fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) x at hD
  rw [divTensor_eq_post, hD.fderiv, ← (divTensorPost x).integral_comp_comm hI]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change divTensorPost x (fderiv ℝ (rotateTensor g V) x) = _
    rw [← divTensor_eq_post, divTensor_rotate g hV]

end YauGap.Geometry
