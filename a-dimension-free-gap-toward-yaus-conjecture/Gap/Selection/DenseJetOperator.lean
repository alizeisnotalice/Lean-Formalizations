module

public import Gap.Selection.DenseHilbertDual

@[expose] public noncomputable section

open Filter Set Function InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Selection

variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem dense_jet_operator_extension (j : D →ₗ[ℝ] H) (hd : DenseRange j)
    (k : D →ₗ[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ u, ‖k u‖ ≤ C*‖j u‖) :
    ∃ K : H →L[ℝ] H, ‖K‖ ≤ C ∧ ∀ u, K (j u) = k u := by
  have hKer : LinearMap.ker j ≤ LinearMap.ker k := by
    intro x hx
    have h₀ := LinearMap.mem_ker.mp hx
    have h := hBound x
    rw [h₀,norm_zero,mul_zero,norm_le_zero_iff] at h
    exact LinearMap.mem_ker.mpr h
  let T : j.range →ₗ[ℝ] H := ((LinearMap.ker j).liftQ k hKer).comp j.quotKerEquivRange.symm.toLinearMap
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
  let K := (T.mkContinuous C hT₁).extend I
  have hEq (x : D) : K (j x) = k x := by
    change K (I ⟨j x,LinearMap.mem_range_self j x⟩) = _
    rw [ContinuousLinearMap.extend_eq _ hI hU]
    exact hT x
  refine ⟨K,ContinuousLinearMap.opNorm_le_bound _ hC ?_,hEq⟩
  intro x
  exact hd.induction_on x (isClosed_le K.continuous.norm (continuous_const.mul continuous_norm))
    (fun u => by
      change ‖K (j u)‖ ≤ C*‖j u‖
      rw [hEq]
      exact hBound u)

theorem dense_symmetric_jet_operator_extension (j : D →ₗ[ℝ] H) (hd : DenseRange j)
    (k : D → H) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ u, ‖k u‖ ≤ C*‖j u‖)
    (hSym : ∀ u v, ⟪k u,j v⟫_ℝ = ⟪j u,k v⟫_ℝ) :
    ∃ K : H →L[ℝ] H, ‖K‖ ≤ C ∧ ∀ u, K (j u) = k u := by
  have hExt {u v : H} (h : ∀ w, ⟪u,j w⟫_ℝ = ⟪v,j w⟫_ℝ) : u = v :=
    denseHilbert_dual_unique j hd h
  let J : D →ₗ[ℝ] H := {
    toFun := k
    map_add' := by
      intro u v
      apply hExt
      intro w
      change ⟪k (u+v),j w⟫_ℝ = ⟪k u+k v,j w⟫_ℝ
      rw [hSym,map_add,inner_add_left,inner_add_left,hSym,hSym]
    map_smul' := by
      intro c v
      apply hExt
      intro w
      change ⟪k (c • v),j w⟫_ℝ = ⟪c • k v,j w⟫_ℝ
      rw [hSym,map_smul,real_inner_smul_left,real_inner_smul_left,hSym] }
  exact dense_jet_operator_extension j hd J hC hBound

end YauGap.Selection
