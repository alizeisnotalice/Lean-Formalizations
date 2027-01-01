module

public import Gap.Selection.DenseHilbertDual

@[expose] public noncomputable section

open Filter Set Function InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Selection

variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

theorem dense_jet_operator_extension_to (j : D →ₗ[ℝ] H) (hd : DenseRange j)
    (k : D →ₗ[ℝ] K) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ u, ‖k u‖ ≤ C*‖j u‖) :
    ∃ A : H →L[ℝ] K, ‖A‖ ≤ C ∧ ∀ u, A (j u) = k u := by
  have hKer : LinearMap.ker j ≤ LinearMap.ker k := by
    intro x hx
    have h₀ := LinearMap.mem_ker.mp hx
    have h := hBound x
    rw [h₀,norm_zero,mul_zero,norm_le_zero_iff] at h
    exact LinearMap.mem_ker.mpr h
  let T : j.range →ₗ[ℝ] K := ((LinearMap.ker j).liftQ k hKer).comp j.quotKerEquivRange.symm.toLinearMap
  have hT (x : D) : T ⟨j x,LinearMap.mem_range_self j x⟩ = k x := by
    unfold T
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hT₁ (x : j.range) : ‖T x‖ ≤ C*‖x‖ := by
    obtain ⟨u,hu⟩ := x.property
    have hx : x = ⟨j u,LinearMap.mem_range_self j u⟩ := Subtype.ext hu.symm
    rw [hx,hT]
    exact hBound u
  let I := j.range.subtypeL
  have hI : DenseRange I := hd.mono (fun y hy => by
    obtain ⟨x,rfl⟩ := hy
    exact ⟨⟨j x,LinearMap.mem_range_self j x⟩,rfl⟩)
  have hU : IsUniformInducing I := (isometry_subtypeVal : Isometry (Subtype.val : j.range → H)).isUniformInducing
  let A : H →L[ℝ] K := (T.mkContinuous C hT₁).extend I
  have hEq (x : D) : A (j x) = k x := by
    change A (I ⟨j x,LinearMap.mem_range_self j x⟩) = _
    rw [ContinuousLinearMap.extend_eq _ hI hU]
    exact hT x
  refine ⟨A,ContinuousLinearMap.opNorm_le_bound _ hC ?_,hEq⟩
  intro x
  exact hd.induction_on x (isClosed_le A.continuous.norm (continuous_const.mul continuous_norm))
    (fun u => by
      change ‖A (j u)‖ ≤ C*‖j u‖
      rw [hEq]
      exact hBound u)

end YauGap.Selection
