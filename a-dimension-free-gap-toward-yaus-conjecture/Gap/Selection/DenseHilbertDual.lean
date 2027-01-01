module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public noncomputable section

open Filter Set InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Selection

variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Extend a bounded functional from the image of any dense test map.
The bound also forces the functional to vanish on the kernel of the map. -/
theorem exists_denseHilbert_dual (ψ : D →ₗ[ℝ] H) (hψ : DenseRange ψ)
    (f : D →ₗ[ℝ] ℝ) {N : ℝ} (hN : 0 ≤ N) (hF : ∀ x, |f x| ≤ N*‖ψ x‖) :
    ∃ u : H, ‖u‖ ≤ N ∧ ∀ x, ⟪u,ψ x⟫_ℝ = f x := by
  have hKer : LinearMap.ker ψ ≤ LinearMap.ker f := by
    intro x hx
    have h₀ := LinearMap.mem_ker.mp hx
    have h := hF x
    rw [h₀,norm_zero,mul_zero,abs_nonpos_iff] at h
    exact LinearMap.mem_ker.mpr h
  let T : ψ.range →ₗ[ℝ] ℝ := ((LinearMap.ker ψ).liftQ f hKer).comp ψ.quotKerEquivRange.symm.toLinearMap
  have hT (x : D) : T ⟨ψ x,LinearMap.mem_range_self ψ x⟩ = f x := by
    unfold T
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.quotKerEquivRange_symm_apply_image]
    exact rfl
  have hT₁ (x : ψ.range) : ‖T x‖ ≤ N*‖x‖ := by
    obtain ⟨y,hy⟩ := x.property
    have hx : x = ⟨ψ y,LinearMap.mem_range_self ψ y⟩ := Subtype.ext hy.symm
    rw [hx,hT,Real.norm_eq_abs]
    exact hF y
  let I := ψ.range.subtypeL
  have hI : DenseRange I := hψ.mono (fun y hy => by
    obtain ⟨x,rfl⟩ := hy
    exact ⟨⟨ψ x,LinearMap.mem_range_self ψ x⟩,rfl⟩)
  have hU : IsUniformInducing I := (isometry_subtypeVal : Isometry (Subtype.val : ψ.range → H)).isUniformInducing
  let g := (T.mkContinuous N hT₁).extend I
  have hEq (x : D) : g (ψ x) = f x := by
    change g (I ⟨ψ x,LinearMap.mem_range_self ψ x⟩) = _
    rw [ContinuousLinearMap.extend_eq _ hI hU]
    exact hT x
  have hgN (x : H) : ‖g x‖ ≤ N*‖x‖ := by
    have hClosed : IsClosed {x : H | ‖g x‖ ≤ N*‖x‖} :=
      isClosed_le g.continuous.norm (continuous_const.mul continuous_norm)
    exact hψ.induction_on x hClosed (fun y => by
      change ‖g (ψ y)‖ ≤ N*‖ψ y‖
      rw [hEq,Real.norm_eq_abs]
      exact hF y)
  let u := (toDual ℝ H).symm g
  refine ⟨u,?_ ,?_⟩
  · rw [show ‖u‖ = ‖g‖ from (toDual ℝ H).symm.norm_map g]
    exact ContinuousLinearMap.opNorm_le_bound _ hN hgN
  · intro x
    rw [show ⟪u,ψ x⟫_ℝ = g (ψ x) from toDual_symm_apply,hEq]

theorem denseHilbert_dual_unique (ψ : D →ₗ[ℝ] H) (hψ : DenseRange ψ)
    {u v : H} (h : ∀ x, ⟪u,ψ x⟫_ℝ = ⟪v,ψ x⟫_ℝ) : u = v := by
  apply ext_inner_right ℝ
  intro x
  exact hψ.induction_on x (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) h

end YauGap.Selection
