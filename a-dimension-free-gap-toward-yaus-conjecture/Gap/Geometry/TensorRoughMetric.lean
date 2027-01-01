module

public import Gap.Geometry.TensorHeatPDE
public import Gap.Geometry.TensorHeatCorrection

/-! # Compatibility of the rough Laplacian with the spherical metric -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem covDTensor_eqOn_round (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → V y = W y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u : Amb n) :
    covDTensor V x u = covDTensor W x u := by
  unfold covDTensor
  rw [fderiv_eqOn_round_tangent hn hV hW he hx (proj_tangent hn hx u)]

theorem lapS_eqOn_round (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → f y = g y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) : lapS f x = lapS g x := by
  unfold lapS divS
  congr 2
  ext1 u
  change proj x (fderiv ℝ (gradS f) x (proj x u)) =
    proj x (fderiv ℝ (gradS g) x (proj x u))
  rw [fderiv_eqOn_round_tangent hn (contDiff_gradS hf) (contDiff_gradS hg)
    (fun y hy => gradS_eqOn_round hn hf hg he hy) hx (proj_tangent hn hx u)]

theorem covDTensor_scalar_metric (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u : Amb n) :
    covDTensor (fun y => f y • proj y) x u = (fderiv ℝ f x (proj x u)) • proj x := by
  let p := fderiv ℝ f x (proj x u)
  have hd := fderiv_smul (hf.differentiable (by simp) x) (contDiff_proj.differentiable (by simp) x)
  have hP (v : Amb n) : proj x ((fderiv ℝ proj x (proj x u) : End n) (proj x v)) = 0 := by
    have hv : ⟪x,proj x v⟫_ℝ = 0 := (real_inner_comm x (proj x v)).symm.trans (proj_tangent hn hx v)
    rw [derivative_round_projection_apply, hv, zero_smul, add_zero, map_smul, map_smul,
      proj_position_zero hn hx, smul_zero, smul_zero]
  ext1 v
  change proj x (fderiv ℝ (fun y => f y • proj y) x (proj x u) (proj x v)) = p • proj x v
  have hd' : fderiv ℝ (fun y => f y • proj y) x = _ := hd
  rw [hd']
  change proj x (f x • ((fderiv ℝ proj x (proj x u) : End n) (proj x v)) +
    p • proj x (proj x v)) = p • proj x v
  rw [map_add, map_smul, map_smul, hP, smul_zero, zero_add,
    proj_idempotent hn hx, proj_idempotent hn hx]

private theorem directional_scalar_eq (hf : ContDiff ℝ ∞ (f : Amb n → ℝ)) (u : Amb n) :
    (fun y => fderiv ℝ f y (proj y u)) = fun y => ⟪u,gradS f y⟫_ℝ := by
  funext y
  rw [(hf.differentiable (by simp) y).hasGradientAt.hasFDerivAt.fderiv]
  change ⟪gradient f y,proj y u⟫_ℝ = ⟪u,proj y (gradient f y)⟫_ℝ
  exact (proj_inner_swap y (gradient f y) u).symm.trans (real_inner_comm _ _)

private theorem second_scalar_directional (hf : ContDiff ℝ ∞ (f : Amb n → ℝ)) (x u : Amb n) :
    fderiv ℝ (fun y => fderiv ℝ f y (proj y u)) x (proj x u) =
      ⟪u,fderiv ℝ (gradS f) x (proj x u)⟫_ℝ := by
  have hD := (innerSL ℝ u).hasFDerivAt.comp x
    ((contDiff_gradS hf).differentiable (by simp) x).hasFDerivAt
  rw [directional_scalar_eq hf u]
  change HasFDerivAt (fun y => ⟪u,gradS f y⟫_ℝ) _ x at hD
  rw [hD.fderiv]
  rfl

/-- On the sphere the metric is parallel, so taking its rough Laplacian leaves
exactly the scalar Laplace--Beltrami operator on its coefficient. -/
theorem roughLapTensor_scalar_metric (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roughLapTensor (fun y => f y • proj y) x = lapS f x • proj x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have he (u : Amb n) :
      covDTensor (fun y => covDTensor (fun z => f z • proj z) y u) x u =
        ⟪u,fderiv ℝ (gradS f) x (proj x u)⟫_ℝ • proj x := by
    let p := fun y => fderiv ℝ f y (proj y u)
    have hp : ContDiff ℝ ∞ p :=
      (hf.fderiv_right (by simp)).clm_apply (contDiff_proj.clm_apply contDiff_const)
    have hF : ContDiff ℝ ∞ (fun y => covDTensor (fun z => f z • proj z) y u) :=
      covDTensor_contDiff (hf.smul contDiff_proj) contDiff_const
    have hG : ContDiff ℝ ∞ (fun y => p y • proj y) := hp.smul contDiff_proj
    have hchange := covDTensor_eqOn_round hn hF hG
      (fun y hy => covDTensor_scalar_metric hn hf hy u) hx u
    rw [hchange,covDTensor_scalar_metric hn hp hx]
    congr 1
    exact second_scalar_directional hf x u
  change ∑ i, covDTensor (fun y => covDTensor (fun z => f z • proj z) y (e i)) x (e i) = _
  simp_rw [he]
  rw [← Finset.sum_smul]
  let D : End n := fderiv ℝ (gradS f) x
  let P : End n := proj x
  change (∑ i, ⟪e i,(D.comp P) (e i)⟫_ℝ) • P =
    (LinearMap.trace ℝ (Amb n) (P.comp (D.comp P)).toLinearMap) • P
  rw [← trace_in_orthonormal_basis e (D.comp P)]
  have hProj : P.comp P = P := ContinuousLinearMap.ext (proj_idempotent hn hx)
  have hProd : (D.comp P).comp P = D.comp P :=
    (ContinuousLinearMap.comp_assoc D P P).trans (congrArg (fun Q => D.comp Q) hProj)
  have hTr := LinearMap.trace_comp_comm' P.toLinearMap (D.comp P).toLinearMap
  rw [← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.toLinearMap_comp, hProd] at hTr
  rw [hTr]

/-- The intrinsic rough Laplacian is linear on smooth tensor fields. -/
theorem roughLapTensor_add_smul {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (a b : ℝ) (x : Amb n) :
    roughLapTensor (fun y => a • V y + b • W y) x =
      a • roughLapTensor V x + b • roughLapTensor W x := by
  have hOne {U T : Amb n → End n} (hU : ContDiff ℝ ∞ U) (hT : ContDiff ℝ ∞ T)
      (y u : Amb n) :
      covDTensor (fun z => a • U z + b • T z) y u =
        a • covDTensor U y u + b • covDTensor T y u := by
    have hU' : ContDiff ℝ ∞ (a • U) := hU.const_smul a
    have hT' : ContDiff ℝ ∞ (b • T) := hT.const_smul b
    change covDTensor (a • U + b • T) y u = _
    rw [covDTensor_add_field hU' hT', covDTensor_smul_field, covDTensor_smul_field]
  have hTwo (u : Amb n) :
      covDTensor (fun y => covDTensor (fun z => a • V z + b • W z) y u) x u =
        a • covDTensor (fun y => covDTensor V y u) x u +
        b • covDTensor (fun y => covDTensor W y u) x u := by
    rw [funext (fun y => hOne hV hW y u)]
    exact hOne (covDTensor_contDiff hV contDiff_const) (covDTensor_contDiff hW contDiff_const) x u
  unfold roughLapTensor
  simp only [hTwo, Finset.sum_add_distrib, Finset.smul_sum]

end YauGap.Geometry
