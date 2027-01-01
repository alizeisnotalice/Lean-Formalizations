module

public import Gap.Geometry.TensorHeatGenerator

/-! # The intrinsic rough spherical Laplacian and the rotation Casimir -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem covDTensor_add_slot (V : Amb n → End n) (x u v : Amb n) :
    covDTensor V x (u+v) = covDTensor V x u + covDTensor V x v := by
  apply ContinuousLinearMap.ext
  intro w
  change proj x (fderiv ℝ V x (proj x (u+v)) (proj x w)) =
    proj x (fderiv ℝ V x (proj x u) (proj x w)) + proj x (fderiv ℝ V x (proj x v) (proj x w))
  simp only [map_add]
  change proj x ((fderiv ℝ V x (proj x u) (proj x w)) +
    (fderiv ℝ V x (proj x v) (proj x w))) = _
  rw [map_add]

theorem covDTensor_smul_slot (V : Amb n → End n) (x u : Amb n) (a : ℝ) :
    covDTensor V x (a • u) = a • covDTensor V x u := by
  apply ContinuousLinearMap.ext
  intro w
  change proj x (fderiv ℝ V x (proj x (a • u)) (proj x w)) =
    a • proj x (fderiv ℝ V x (proj x u) (proj x w))
  simp only [map_smul]
  change proj x (a • fderiv ℝ V x (proj x u) (proj x w)) = _
  rw [map_smul]

theorem covDTensor_add_field {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x u : Amb n) :
    covDTensor (V+W) x u = covDTensor V x u + covDTensor W x u := by
  have hD := fderiv_add (hV.differentiable (by simp) x) (hW.differentiable (by simp) x)
  unfold covDTensor
  rw [hD]
  apply ContinuousLinearMap.ext
  intro z
  change proj x (fderiv ℝ V x (proj x u) (proj x z) + fderiv ℝ W x (proj x u) (proj x z)) = _
  rw [map_add]
  rfl

theorem covDTensor_smul_field (a : ℝ) (V : Amb n → End n) (x u : Amb n) :
    covDTensor (a • V) x u = a • covDTensor V x u := by
  unfold covDTensor
  rw [fderiv_const_smul_field]
  apply ContinuousLinearMap.ext
  intro z
  change proj x (a • (fderiv ℝ V x (proj x u) (proj x z))) = _
  rw [map_smul]
  rfl

private def secondCovDTensorBilinear
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] End n :=
  LinearMap.mk₂ ℝ (fun u v => covDTensor (fun y => covDTensor V y v) x u)
    (fun u w v => covDTensor_add_slot _ x u w)
    (fun c u v => covDTensor_smul_slot _ x u c)
    (by
      intro u v w
      have he : (fun y => covDTensor V y (v+w)) =
          (fun y => covDTensor V y v) + (fun y => covDTensor V y w) :=
        funext fun y => covDTensor_add_slot V y v w
      rw [he,covDTensor_add_field (covDTensor_contDiff hV contDiff_const)
        (covDTensor_contDiff hV contDiff_const)])
    (by
      intro a u v
      have he : (fun y => covDTensor V y (a • v)) = a • (fun y => covDTensor V y v) :=
        funext fun y => covDTensor_smul_slot V y v a
      rw [he,covDTensor_smul_field])

/-- The trace of the genuine second covariant derivative, using a fixed full
orthonormal basis in the ambient Euclidean space. The radial derivative
drops out because the derivative slot is projected. -/
def roughLapTensor (V : Amb n → End n) (x : Amb n) : End n :=
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, covDTensor (fun y => covDTensor V y (b i)) x (b i)

theorem roughLapTensor_contDiff {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (roughLapTensor V) :=
  ContDiff.sum (fun i _ => covDTensor_contDiff (covDTensor_contDiff hV contDiff_const) contDiff_const)

theorem roughLapTensor_eq_orthonormalBasis {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    roughLapTensor V x = ∑ i, covDTensor (fun y => covDTensor V y (b i)) x (b i) :=
  sum_bilinear_diagonal_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) b (secondCovDTensorBilinear hV x)

theorem norm_round_radial_unit (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ = 1 := by
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),hx,inv_mul_cancel₀ hr.ne']

theorem roughLapTensor_eq_frame (hn : 0 < n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x)) :
    roughLapTensor V x = roughLapTensorInFrame b V := by
  let z := (Real.sqrt (n : ℝ))⁻¹ • x
  let e : Fin (n+2) → Amb n := Fin.cons z (fun i => b i)
  have he : Orthonormal ℝ e := by
    change Orthonormal ℝ (Matrix.vecCons z (fun i : Fin (n+1) => (b i : Amb n)))
    refine orthonormal_vecCons_iff.mpr ⟨norm_round_radial_unit hn hx,?_,b.orthonormal⟩
    intro i
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
    simp only [z,real_inner_smul_left,h,mul_zero]
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB (i : Fin (n+2)) : B i = e i :=
    congrFun (OrthonormalBasis.coe_mk he hSpan.ge) i
  let C := secondCovDTensorBilinear hV x
  have hEq := sum_bilinear_diagonal_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) B C
  simp only [hB] at hEq
  have hZero : C z z = 0 := by
    have hZ : proj x z = 0 := by
      rw [show z = (Real.sqrt (n : ℝ))⁻¹ • x from rfl,map_smul,proj_position_zero hn hx,smul_zero]
    change covDTensor (fun y => covDTensor V y z) x z = 0
    unfold covDTensor
    rw [hZ,map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
  rw [Fin.sum_univ_succ (f := fun i => C (e i) (e i))] at hEq
  change roughLapTensor V x = C z z + roughLapTensorInFrame b V at hEq
  rwa [hZero,zero_add] at hEq

theorem tensorRotation_generator_rough (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hSym : ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let K := fun i j => planeKilling (e i) (e j)
    (1 / (2*(n : ℝ))) • (∑ i, ∑ j, tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x) =
      roughLapTensor V x +
        (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x) := by
  have hDim : Module.finrank ℝ (roundTangent x) = n+1 := by
    have : Fact (Module.finrank ℝ (Amb n) = (n+1)+1) := ⟨finrank_euclideanSpace_fin⟩
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    have hNonzero := (Real.sqrt_pos.mpr (show (0 : ℝ) < n from by exact_mod_cast hn)).ne'
    exact hNonzero (hx.symm.trans (by simp [h]))
  let b := (stdOrthonormalBasis ℝ (roundTangent x)).reindex (finCongr hDim)
  rw [roughLapTensor_eq_frame hn hV hx b]
  exact tensorRotation_generator_standard hn hV hTan hx hSym b

end YauGap.Geometry
