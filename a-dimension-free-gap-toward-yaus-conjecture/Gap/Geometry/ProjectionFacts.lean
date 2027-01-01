module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace

/-! # Trace and energy of actual orthogonal projections -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace YauGap.Geometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem trace_projection (W : Submodule ℝ V) :
    LinearMap.trace ℝ V W.starProjection.toLinearMap = (Module.finrank ℝ W : ℝ) := by
  let P := W.orthogonalProjectionOnto.toLinearMap
  have hi : P.comp W.subtype = LinearMap.id := by
    ext x
    exact congrArg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self x)
  change LinearMap.trace ℝ V (W.subtype.comp P) = _
  rw [LinearMap.trace_comp_comm', hi, LinearMap.trace_id]

theorem inner_project_left (W : Submodule ℝ V) (x y : V) :
    ⟪W.starProjection x, y⟫_ℝ = ⟪W.starProjection x, W.starProjection y⟫_ℝ := by
  rw [Submodule.inner_starProjection_left_eq_right W x y,
    Submodule.inner_starProjection_left_eq_right W x (W.starProjection y),
    Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem y)]

theorem inner_project_nonneg (W : Submodule ℝ V) (x : V) :
    0 ≤ ⟪W.starProjection x, x⟫_ℝ := by
  rw [inner_project_left, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem inner_project_le (W : Submodule ℝ V) (x : V) :
    ⟪W.starProjection x, x⟫_ℝ ≤ ⟪x, x⟫_ℝ := by
  rw [inner_project_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le x) _

/-- Contraction in an orthonormal basis, with no dimension-dependent factors. -/
theorem trace_in_orthonormal_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (T : V →L[ℝ] V) :
    LinearMap.trace ℝ V T.toLinearMap = ∑ i, ⟪b i, T (b i)⟫_ℝ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact b.repr_apply_apply (T (b i)) i

end YauGap.Geometry
