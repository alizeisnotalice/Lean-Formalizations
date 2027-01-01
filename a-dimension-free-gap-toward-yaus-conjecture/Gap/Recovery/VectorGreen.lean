module

public import Gap.Geometry.VectorRoughLaplacian
public import Gap.Geometry.TensorDivergence

/-! # The Green formula for the physical one-form heat -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem tensor_inner_adjoint_trace (T S : End n) :
    ⟪Geometry.tensorCoordinates T.adjoint, Geometry.tensorCoordinates S⟫_ℝ =
      LinearMap.trace ℝ (Amb n) (T.comp S).toLinearMap := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [PiLp.inner_apply, Fintype.sum_prod_type, trace_in_orthonormal_basis e]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  change (∑ j, ⟪e j, S (e i)⟫_ℝ * ⟪e j,T.adjoint (e i)⟫_ℝ) = ⟪e i,T (S (e i))⟫_ℝ
  calc
    _ = ∑ j, ⟪S (e i),e j⟫_ℝ * ⟪e j,T.adjoint (e i)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [real_inner_comm (e j) (S (e i))]
    _ = _ := by rw [e.sum_inner_mul_inner,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]

private theorem divS_apply_tangent_tensor {T : Amb n → End n} {Z : Amb n → Amb n}
    (hT : ContDiff ℝ ∞ T) (hZ : ContDiff ℝ ∞ Z)
    {x : Amb n} (hZtan : ⟪Z x,x⟫_ℝ = 0)
    (hTtan : ∀ u, ⟪T x u,x⟫_ℝ = 0) (hTrad : T x x = 0) :
    divS (fun z => T z (Z z)) x =
      ⟪divTensor T x,Z x⟫_ℝ + ⟪Geometry.tensorCoordinates (T x).adjoint, Geometry.tensorCoordinates (covD Z x)⟫_ℝ := by
  let P := proj x
  let D := fderiv ℝ T x
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hD := fderiv_clm_apply (hT.differentiable (by simp) x) (hZ.differentiable (by simp) x)
  have hPZ : P (Z x) = Z x := by
    change proj x (Z x) = Z x
    rw [proj_apply,real_inner_comm (Z x) x,hZtan,zero_smul,smul_zero,sub_zero]
  have hPT : ∀ u, P (T x u) = T x u := fun u => by
    change proj x (T x u) = T x u
    rw [proj_apply,real_inner_comm (T x u) x,hTtan,zero_smul,smul_zero,sub_zero]
  have hTP : ∀ u, T x (P u) = T x u :=
    DFunLike.congr_fun (comp_proj_of_annihilates hTrad)
  have hTpair : ⟪Geometry.tensorCoordinates (T x).adjoint, Geometry.tensorCoordinates (covD Z x)⟫_ℝ =
      ∑ i, ⟪e i,P (T x (fderiv ℝ Z x (P (e i))))⟫_ℝ := by
    rw [tensor_inner_adjoint_trace,trace_in_orthonormal_basis e]
    apply Finset.sum_congr rfl
    intro i hi
    change ⟪e i,T x (P (fderiv ℝ Z x (P (e i))))⟫_ℝ = _
    rw [hTP,hPT]
  rw [divS,trace_in_orthonormal_basis e,divTensor,sum_inner,hTpair,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let u := e i
  change ⟪u,P (fderiv ℝ (fun z => T z (Z z)) x (P u))⟫_ℝ =
    ⟪P ((D (P u)).adjoint (P u)),Z x⟫_ℝ + ⟪u,P (T x (fderiv ℝ Z x (P u)))⟫_ℝ
  rw [hD]
  change ⟪u,P (T x (fderiv ℝ Z x (P u))+(D (P u)) (Z x))⟫_ℝ = _
  rw [map_add,inner_add_right,← proj_inner_swap x u ((D (P u)) (Z x)),
    proj_inner_swap x ((D (P u)).adjoint (P u)) (Z x),hPZ,
    ContinuousLinearMap.adjoint_inner_left,add_comm]

private theorem roughLapVector_eq_div_adjoint {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (x : Amb n) : roughLapVector Y x = divTensor (fun z => (covD Y z).adjoint) x := by
  let J := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : fderiv ℝ (fun z => (covD Y z).adjoint) x = J.comp (fderiv ℝ (covD Y) x) :=
    (J.hasFDerivAt.comp x ((contDiff_covD hY).differentiable (by simp) x).hasFDerivAt).fderiv
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold roughLapVector divTensor
  rw [hF]
  apply Finset.sum_congr rfl
  intro i hi
  change _ = proj x (((fderiv ℝ (covD Y) x
    (proj x (e i))).adjoint).adjoint (proj x (e i)))
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- The actual rough Laplacian on tangent vector fields, paired with a smooth
vector test, is the negative covariant derivative energy. -/
theorem round_rough_vector_green (hn : 0 < n) {Y Z : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hZtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Z x,x⟫_ℝ = 0) :
    (∫ x, ⟪roughLapVector Y x,Z x⟫_ℝ ∂round n) =
      -(∫ x, ⟪Geometry.tensorCoordinates (covD Y x),Geometry.tensorCoordinates (covD Z x)⟫_ℝ ∂round n) := by
  let T := fun x => (covD Y x).adjoint
  let J := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv
  have hT : ContDiff ℝ ∞ T := J.contDiff.comp (contDiff_covD hY)
  have hTrad (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : T x x = 0 := by
    apply ext_inner_left ℝ
    intro v
    change ⟪v,(covD Y x).adjoint x⟫_ℝ = ⟪v,0⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right]
    exact proj_tangent hn hx _
  have hTtan (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u : Amb n) : ⟪T x u,x⟫_ℝ = 0 := by
    change ⟪(covD Y x).adjoint u,x⟫_ℝ = 0
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hR : covD Y x x = 0 := by
      change proj x (fderiv ℝ Y x (proj x x)) = 0
      have h : proj x x = 0 := by
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
        rw [proj_apply,real_inner_self_eq_norm_sq,hx,Real.sq_sqrt hnR.le,smul_smul,inv_mul_cancel₀ hnR.ne',
          one_smul,sub_self]
      rw [h,map_zero,map_zero]
    rw [hR,inner_zero_right]
  have hs := integral_divS_eq_zero hn (hT.clm_apply hZ) (fun x hx => hTtan x hx _)
  have heq : (fun x => divS (fun z => T z (Z z)) x) =ᵐ[round n]
      fun x => ⟪divTensor T x,Z x⟫_ℝ + ⟪Geometry.tensorCoordinates (covD Y x),Geometry.tensorCoordinates (covD Z x)⟫_ℝ := by
    filter_upwards [round_support n] with x hx
    rw [divS_apply_tangent_tensor hT hZ (hZtan x hx) (hTtan x hx) (hTrad x hx)]
    change _ + ⟪Geometry.tensorCoordinates ((covD Y x).adjoint.adjoint),_⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_adjoint]
  have hr := isotropic_round_stress hn
  have hC : Continuous (Geometry.tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hi : Integrable (fun x => ⟪divTensor T x,Z x⟫_ℝ) (round n) := hr.integrable ((contDiff_divTensor hT).continuous.inner hZ.continuous)
  have hj : Integrable (fun x => ⟪Geometry.tensorCoordinates (covD Y x),Geometry.tensorCoordinates (covD Z x)⟫_ℝ)
      (round n) := hr.integrable ((hC.comp (contDiff_covD hY).continuous).inner
    (hC.comp (contDiff_covD hZ).continuous))
  rw [integral_congr_ae heq,integral_add hi hj] at hs
  simpa only [roughLapVector_eq_div_adjoint hY] using eq_neg_of_add_eq_zero_left hs

end YauGap.Recovery
