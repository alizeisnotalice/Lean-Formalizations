module

public import Gap.Angular.TensorCurl
public import Gap.Geometry.TensorHeatDivergence
public import Gap.Geometry.TensorHeatHorizontal
public import Gap.Geometry.RoundOneForm

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

/-- Differentiating the zero normal column gives the precise normal
correction in the ambient column expression for a covariant derivative. -/
theorem tangentTensor_diff_radial (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W)
    {x u : Amb n} (hx : ‖x‖ = Real.sqrt n) (hu : ⟪u,x⟫_ℝ = 0) :
    fderiv ℝ W x u x = - W x u := by
  let F := fun y ↦ W y y
  have hF : ContDiff ℝ ∞ F := hW.clm_apply contDiff_id
  have hSin : fderiv ℝ F x u = fderiv ℝ (fun _ : Amb n ↦ (0 : Amb n)) x u :=
    fderiv_eqOn_round_tangent hn hF contDiff_const (fun y hy ↦ (hTan y hy).1) hx hu
  change fderiv ℝ (fun y ↦ W y (id y)) x u = _ at hSin
  rw [fderiv_clm_apply (hW.differentiable (by simp) x) differentiableAt_id,
    fderiv_id, fderiv_const_apply] at hSin
  change W x u + fderiv ℝ W x u x = 0 at hSin
  exact eq_neg_of_add_eq_zero_right hSin

theorem tensorColumn_covD (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
    covD (fun y ↦ W y v) x u =
      covDTensor W x u v - (⟪x,v⟫_ℝ / n) • W x (proj x u) := by
  let P := proj x
  let D := fderiv ℝ W x (P u)
  have hDer : fderiv ℝ (fun y ↦ W y v) x = (fderiv ℝ W x).flip v := by
    rw [fderiv_clm_apply (hW.differentiable (by simp) x) (differentiableAt_const v),
      fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  unfold covD covDTensor
  rw [hDer]
  change P (D v) = P (D (P v)) - (⟪x,v⟫_ℝ / n) • W x (P u)
  have hT : P (W x (P u)) = W x (P u) := by
    have he : ⟪x,W x (P u)⟫_ℝ = 0 := (real_inner_comm _ _).trans ((hTan x hx).2 _)
    rw [proj_apply,he,zero_smul,smul_zero,sub_zero]
  have hD : D x = -W x (P u) := tangentTensor_diff_radial hn hW hTan hx (proj_tangent hn hx u)
  let c := ⟪x,v⟫_ℝ / n
  have hSplit : v = P v + c • x := by
    change v = proj x v+c • x
    rw [proj_apply,smul_smul]
    have hc : (n : ℝ)⁻¹ * ⟪x,v⟫_ℝ = c := by simp only [c,div_eq_mul_inv,mul_comm]
    rw [hc,sub_add_cancel]
  calc
    P (D v) = P (D (P v+c • x)) := congrArg (fun z ↦ P (D z)) hSplit
    _ = _ := by rw [map_add,map_smul,hD,map_add,map_smul,map_neg,hT,smul_neg,sub_eq_add_neg]

/-- The divergence correction is the radial coefficient times the genuine
trace of the symmetric tensor. -/
theorem tensorColumn_divS (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    divS (fun y ↦ W y v) x = ⟪divTensor W x,v⟫_ℝ -
      (⟪x,v⟫_ℝ / n) * LinearMap.trace ℝ (Amb n) (W x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  simp only [divS,trace_in_orthonormal_basis b]
  simp only [tensorColumn_covD hn hW hTan hx,inner_sub_right,real_inner_smul_right,
    Finset.sum_sub_distrib,Finset.mul_sum]
  have hTr (i : Fin (n+2)) : W x (proj x (b i)) = W x (b i) := by
    simp only [proj_apply,map_sub,map_smul,(hTan x hx).1,smul_zero,sub_zero]
  have hL : (∑ i, ⟪b i,covDTensor W x (b i) v⟫_ℝ) = ⟪divTensor W x,v⟫_ℝ := by
    rw [divTensor,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    unfold covDTensor
    rw [proj_inner_swap,ContinuousLinearMap.adjoint_inner_left,proj_inner_swap]
    rfl
  simp only [hTr,hL]

end YauGap.Geometry
