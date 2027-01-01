module

public import Gap.Angular.TensorBochner
public import Gap.Geometry.TensorRoughLaplacian

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensor_inner_eq_adjoint_trace (S T : End n) :
    ⟪tensorCoordinates S,tensorCoordinates T⟫_ℝ =
      LinearMap.trace ℝ (Amb n) (S.adjoint.comp T).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  rw [trace_in_orthonormal_basis b, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply,RCLike.conj_to_real]
  change (∑ j, ⟪b j,T (b i)⟫_ℝ * ⟪b j,S (b i)⟫_ℝ) = ⟪b i,S.adjoint (T (b i))⟫_ℝ
  calc
    _ = ∑ j, ⟪T (b i),b j⟫_ℝ * ⟪b j,S (b i)⟫_ℝ :=
      Finset.sum_congr rfl (fun j _ ↦ congrArg (fun r : ℝ ↦ r * ⟪b j,S (b i)⟫_ℝ) (real_inner_comm _ _))
    _ = ⟪T (b i),S (b i)⟫_ℝ := b.sum_inner_mul_inner _ _
    _ = _ := (real_inner_comm _ _).trans (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem tensorPair_project_right {x : Amb n} (S T : End n)
    (hS : S x = 0 ∧ ∀ u, ⟪S u,x⟫_ℝ = 0) :
    ⟪tensorCoordinates S,tensorCoordinates ((proj x).comp (T.comp (proj x)))⟫_ℝ =
      ⟪tensorCoordinates S,tensorCoordinates T⟫_ℝ := by
  let P := proj x
  have hSP : S.comp P = S := comp_proj_of_annihilates hS.1
  have hPS : P.comp S = S := by
    ext1 u
    change proj x (S u) = S u
    rw [proj_apply,show ⟪x,S u⟫_ℝ = 0 from (real_inner_comm _ _).trans (hS.2 u),
      zero_smul,smul_zero,sub_zero]
  have hAdjP : P.adjoint = P := by
    ext1 u
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact proj_inner_swap x _ _
  have hSA : S.adjoint.comp P = S.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint hPS
    simpa only [ContinuousLinearMap.adjoint_comp,hAdjP] using h
  have hAS : P.comp S.adjoint = S.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint hSP
    simpa only [ContinuousLinearMap.adjoint_comp,hAdjP] using h
  rw [tensor_inner_eq_adjoint_trace,tensor_inner_eq_adjoint_trace]
  change LinearMap.trace ℝ (Amb n) (S.adjoint.comp (P.comp (T.comp P))).toLinearMap = _
  rw [← ContinuousLinearMap.comp_assoc,hSA,← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.toLinearMap_comp,LinearMap.trace_comp_comm']
  rw [← ContinuousLinearMap.toLinearMap_comp,← ContinuousLinearMap.comp_assoc,hAS]

theorem covDTensor_has_tangent_slots (hn : 0 < n) (W : Amb n → End n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    covDTensor W x v x = 0 ∧ ∀ u, ⟪covDTensor W x v u,x⟫_ℝ = 0 := by
  unfold covDTensor
  constructor
  · simp only [ContinuousLinearMap.comp_apply,proj_position_zero hn hx,map_zero]
  · intro u
    exact proj_tangent hn hx _

theorem tensor_inner_metric_derivative {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) {x : Amb n} (u : Amb n)
    (hTanV : V x x = 0 ∧ ∀ w, ⟪V x w,x⟫_ℝ = 0)
    (hTanW : W x x = 0 ∧ ∀ w, ⟪W x w,x⟫_ℝ = 0) :
    fderiv ℝ (fun y ↦ ⟪tensorCoordinates (V y),tensorCoordinates (W y)⟫_ℝ) x (proj x u) =
      ⟪tensorCoordinates (covDTensor V x u),tensorCoordinates (W x)⟫_ℝ +
      ⟪tensorCoordinates (V x),tensorCoordinates (covDTensor W x u)⟫_ℝ := by
  let L : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hD {F : Amb n → End n} (hF : ContDiff ℝ ∞ F) :
      fderiv ℝ (fun y ↦ L (F y)) x = L.comp (fderiv ℝ F x) :=
    (L.hasFDerivAt.comp x ((hF.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hDV : ContDiff ℝ ∞ (fun y ↦ L (V y)) := L.contDiff.comp hV
  have hDW : ContDiff ℝ ∞ (fun y ↦ L (W y)) := L.contDiff.comp hW
  change fderiv ℝ (fun y ↦ ⟪L (V y),L (W y)⟫_ℝ) x (proj x u) = _
  rw [fderiv_inner_apply ℝ ((hDV.differentiable (by simp)) x) ((hDW.differentiable (by simp)) x) _,
    hD hV,hD hW,add_comm]
  change ⟪tensorCoordinates (fderiv ℝ V x (proj x u)),tensorCoordinates (W x)⟫_ℝ + _ = _
  have h₁ := tensorPair_project_right (W x) (fderiv ℝ V x (proj x u)) hTanW
  have h₂ := tensorPair_project_right (V x) (fderiv ℝ W x (proj x u)) hTanV
  exact congrArg₂ (·+·) ((real_inner_comm _ _).trans (h₁.symm.trans (real_inner_comm _ _))) h₂.symm


end YauGap.Geometry
