module
public import Gap.Core.Entropy.Chain

/-! # The completed Hessian square behind Fisher dissipation -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace YauGap.Entropy
open YauGap.Geometry
variable {n : ℕ}

def outer (v : Amb n) : End n := (innerSL ℝ v).smulRight v

theorem outer_symm (v u z : Amb n) : ⟪outer v u,z⟫_ℝ = ⟪u,outer v z⟫_ℝ := by
  change ⟪⟪v,u⟫_ℝ • v,z⟫_ℝ = ⟪u,⟪v,z⟫_ℝ • v⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm u]
  ring

theorem outer_pair (v : Amb n) (T : End n) :
    ⟪tensorCoordinates T,tensorCoordinates (outer v)⟫_ℝ = ⟪v,T v⟫_ℝ := by
  rw [tensor_inner_eq_trace _ _ (outer_symm _)]
  have he : ((outer v).comp T).toLinearMap =
      ((innerSL ℝ v).comp T).toLinearMap.smulRight v := by
    ext1 u; rfl
  rw [he,LinearMap.trace_smulRight]
  rfl

theorem outer_sq (v : Amb n) : ‖tensorCoordinates (outer v)‖ ^ 2 = ‖v‖ ^ 4 := by
  rw [← real_inner_self_eq_norm_sq,outer_pair]
  change ⟪v,⟪v,v⟫_ℝ • v⟫_ℝ = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem energy_cost (T : End n) (v : Amb n) (a : ℝ) :
    2*a*⟪v,T v⟫_ℝ - a^2*‖v‖^4 ≤ hsSq T := by
  have h := sq_nonneg ‖tensorCoordinates T - a • tensorCoordinates (outer v)‖
  rw [norm_sub_sq_real,real_inner_smul_right,outer_pair,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,outer_sq] at h
  unfold hsSq
  linarith

end YauGap.Entropy
