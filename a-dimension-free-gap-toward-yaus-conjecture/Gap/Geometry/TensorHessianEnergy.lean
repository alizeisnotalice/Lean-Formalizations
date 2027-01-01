module

public import Gap.Geometry.TensorHessianLie
public import Gap.Geometry.TensorGradientTrace

/-! # The full second covariant derivative and its horizontal Lie trace -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem exists_round_adapted_basis (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x),
      ∃ e : OrthonormalBasis (Fin (n+2)) ℝ (Amb n),
        e 0 = (Real.sqrt (n : ℝ))⁻¹ • x ∧ ∀ i, e i.succ = (b i : Amb n) := by
  have hDim : Module.finrank ℝ (roundTangent x) = n+1 := by
    have : Fact (Module.finrank ℝ (Amb n) = (n+1)+1) := ⟨finrank_euclideanSpace_fin⟩
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    exact (Real.sqrt_pos.mpr (show (0 : ℝ) < n from by exact_mod_cast hn)).ne'
      (hx.symm.trans (by simp [h]))
  let b := (stdOrthonormalBasis ℝ (roundTangent x)).reindex (finCongr hDim)
  let z := (Real.sqrt (n : ℝ))⁻¹ • x
  let e : Fin (n+2) → Amb n := Fin.cons z (fun i => b i)
  have he : Orthonormal ℝ e := by
    change Orthonormal ℝ (Matrix.vecCons z (fun i : Fin (n+1) => (b i : Amb n)))
    refine orthonormal_vecCons_iff.mpr ⟨norm_round_radial_unit hn hx,?_,b.orthonormal⟩
    intro i
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
    simp only [z,real_inner_smul_left,h,mul_zero]
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let E := OrthonormalBasis.mk he hSpan.ge
  have hE (i : Fin (n+2)) : E i = e i := congrFun (OrthonormalBasis.coe_mk he hSpan.ge) i
  exact ⟨b,E,hE 0,fun i => hE i.succ⟩

/-- Both derivative slots of the genuine second covariant derivative are
projected into the sphere tangent. The remaining endomorphism carries the
original two tangent slots. -/
def covD2Tensor (V : Amb n → End n) (x w u : Amb n) : End n :=
  covDTensor (fun y => covDTensor V y (proj x u)) x w

def tensorHessianSq (V : Amb n → End n) (x : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, ∑ j, hsSq (covD2Tensor V x (e i) (e j))

theorem covD2Tensor_linear {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    ∃ L : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] End n, ∀ w u, L w u = covD2Tensor V x w u := by
  refine ⟨LinearMap.mk₂ ℝ (covD2Tensor V x) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  · intro w v u
    exact covDTensor_add_slot _ _ _ _
  · intro a w u
    exact covDTensor_smul_slot _ _ _ _
  · intro w u v
    have he : (fun y => covDTensor V y (proj x (u+v))) =
        (fun y => covDTensor V y (proj x u)) + (fun y => covDTensor V y (proj x v)) := by
      funext y
      rw [map_add,covDTensor_add_slot]
      rfl
    unfold covD2Tensor
    rw [he,covDTensor_add_field (covDTensor_contDiff hV contDiff_const)
      (covDTensor_contDiff hV contDiff_const)]
  · intro a w u
    have he : (fun y => covDTensor V y (proj x (a • u))) =
        a • (fun y => covDTensor V y (proj x u)) := by
      funext y
      rw [map_smul,covDTensor_smul_slot]
      rfl
    unfold covD2Tensor
    rw [he,covDTensor_smul_field]

private theorem sum_hsSq_linear_basis_eq (b c : OrthonormalBasis (Fin (n+2)) ℝ (Amb n))
    (L : Amb n →ₗ[ℝ] End n) :
    (∑ i, hsSq (L (b i))) = ∑ i, hsSq (L (c i)) := by
  let D := tensorCoordinates.comp L
  let Q : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => ⟪D u,D v⟫_ℝ)
      (by intro u v w; simp only [map_add,inner_add_left])
      (by intro a u v; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
      (by intro u v w; simp only [map_add,inner_add_right])
      (by intro a u v; simp only [map_smul,real_inner_smul_right,smul_eq_mul])
  have hQ (u : Amb n) : Q u u = hsSq (L u) := by
    change ⟪D u,D u⟫_ℝ = ‖D u‖^2
    exact real_inner_self_eq_norm_sq _
  simpa only [hQ] using sum_bilinear_diagonal_basis_eq b c Q

theorem tensorHessianSq_eq_orthonormalBasis {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (x : Amb n) (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    tensorHessianSq V x = ∑ i, ∑ j, hsSq (covD2Tensor V x (b i) (b j)) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨L,hL⟩ := covD2Tensor_linear hV x
  change (∑ i, ∑ j, hsSq (covD2Tensor V x (e i) (e j))) = _
  simp_rw [← hL]
  calc
    _ = ∑ i, ∑ j, hsSq (L (e i) (b j)) :=
      Finset.sum_congr rfl fun i _ => sum_hsSq_linear_basis_eq e b (L (e i))
    _ = ∑ j, ∑ i, hsSq ((L.flip (b j)) (e i)) := Finset.sum_comm
    _ = ∑ j, ∑ i, hsSq (L (b i) (b j)) :=
      Finset.sum_congr rfl fun j _ => sum_hsSq_linear_basis_eq e b (L.flip (b j))
    _ = _ := Finset.sum_comm

theorem tensorHessianSq_eq_tangentFrame (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x))
    (e : OrthonormalBasis (Fin (n+2)) ℝ (Amb n))
    (hz : e 0 = (Real.sqrt (n : ℝ))⁻¹ • x) (he : ∀ i, e i.succ = (b i : Amb n)) :
    tensorHessianSq V x = ∑ i, ∑ j,
      hsSq (covDTensor (fun y => covDTensor V y (b j : Amb n)) x (b i : Amb n)) := by
  have hZ : proj x (e 0) = 0 := by rw [hz,map_smul,proj_position_zero hn hx,smul_zero]
  have hTan (i : Fin (n+1)) : proj x (b i : Amb n) = b i := by
    rw [proj_apply,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property,
      zero_smul,smul_zero,sub_zero]
  have h0 (u : Amb n) : covD2Tensor V x (e 0) u = 0 := by
    unfold covD2Tensor covDTensor
    rw [hZ,map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
  have h1 (w : Amb n) : covD2Tensor V x w (e 0) = 0 := by
    unfold covD2Tensor
    rw [hZ]
    have h : (fun y => covDTensor V y 0) = fun _ => 0 := by
      funext y
      unfold covDTensor
      rw [map_zero,map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
    rw [h]
    unfold covDTensor
    have hz' : fderiv ℝ (fun _ : Amb n => (0 : End n)) x = 0 := by simp
    rw [hz',show (0 : Amb n →L[ℝ] End n) (proj x w) = 0 from rfl,
      ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
  have hN : hsSq (0 : End n) = 0 := by unfold hsSq; simp
  have hRow (i : Fin (n+2)) : (∑ j, hsSq (covD2Tensor V x (e i) (e j))) =
      ∑ j : Fin (n+1), hsSq (covD2Tensor V x (e i) (e j.succ)) := by
    rw [Fin.sum_univ_succ (f := fun j => hsSq (covD2Tensor V x (e i) (e j))),h1,hN,zero_add]
  rw [tensorHessianSq_eq_orthonormalBasis hV x e]
  simp_rw [hRow]
  rw [Fin.sum_univ_succ (f := fun i => ∑ j : Fin (n+1), hsSq (covD2Tensor V x (e i) (e j.succ)))]
  simp only [h0,hN,Finset.sum_const_zero,zero_add]
  simp only [he,covD2Tensor,hTan]

end YauGap.Geometry
