module

public import Gap.Angular.BivectorGeometry
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Positive

open InnerProductSpace
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

/-- The direction and mass of a column. A zero column has no sampling weight. -/
noncomputable def columnDirection (u : H) : H := ‖u‖⁻¹ • u

noncomputable def columnWeight (u : H) : ℝ := ‖u‖ ^ 2

theorem columnDirection_norm {u : H} (hu : u ≠ 0) : ‖columnDirection u‖ = 1 := by
  rw [columnDirection, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem columnWeight_rankOne (u : H) :
    columnWeight u • rankOne ℝ (columnDirection u) (columnDirection u) = rankOne ℝ u u := by
  by_cases hu : u = 0
  · simp [hu, columnWeight]
  ext v
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  change columnWeight u • (rankOne ℝ (columnDirection u) (columnDirection u)) v = _
  simp only [columnWeight, columnDirection, rankOne_apply,
    real_inner_smul_left, smul_smul]
  congr 1
  field_simp

theorem sum_columnWeight (u : ι → H) [FiniteDimensional ℝ H]
    (B : H →L[ℝ] H) (hB : B = ∑ i, rankOne ℝ (u i) (u i))
    (htr : LinearMap.trace ℝ H B.toLinearMap = 1) :
    ∑ i, columnWeight (u i) = 1 := by
  rw [hB, ContinuousLinearMap.toLinearMap_sum, map_sum] at htr
  simpa only [trace_rankOne, real_inner_self_eq_norm_sq, columnWeight] using htr

theorem column_tangent (u : ι → H) {B : H →L[ℝ] H} {x : H}
    (hB : B = ∑ i, rankOne ℝ (u i) (u i)) (hx : B x = 0) (i : ι) :
    ⟪x, columnDirection (u i)⟫ = 0 := by
  rw [hB, _root_.sum_apply] at hx
  have hzero : ∑ j, ⟪u j, x⟫ ^ 2 = 0 := by
    have hh := congrArg (fun y ↦ ⟪y, x⟫) hx
    simpa only [sum_inner, rankOne_apply, real_inner_smul_left, ← pow_two, inner_zero_left] using hh
  have hi : ⟪u i, x⟫ ^ 2 ≤ 0 := by
    rw [← hzero]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ⟪u j, x⟫) (Finset.mem_univ i)
  have hix : ⟪u i, x⟫ = 0 := by nlinarith
  rw [columnDirection, real_inner_smul_right, real_inner_comm (u i) x, hix, mul_zero]

/-- A positive trace-one operator annihilating the radial direction is the
second moment of finitely many unit tangent vectors. -/
theorem finite_normal_sampling [FiniteDimensional ℝ H] {B : H →L[ℝ] H} {x : H}
    (hB : B.IsPositive) (hx : B x = 0) (htr : LinearMap.trace ℝ H B.toLinearMap = 1) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (ν : Fin k → H),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, ‖ν i‖ = 1 ∧ ⟪x, ν i⟫ = 0) ∧
      (∑ i, p i • rankOne ℝ (ν i) (ν i)) = B := by
  classical
  obtain ⟨k, u, hr⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hB
  have hsum := sum_columnWeight u B hr htr
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    push Not at h
    simp [h, columnWeight] at hsum
  let ν : Fin k → H := fun i ↦ if u i = 0 then columnDirection (u j) else columnDirection (u i)
  refine ⟨k, fun i ↦ columnWeight (u i), ν, fun _ ↦ sq_nonneg _, hsum, ?_, ?_⟩
  · intro i
    dsimp only [ν]
    split
    · exact ⟨columnDirection_norm hj, column_tangent u hr hx j⟩
    · exact ⟨columnDirection_norm ‹_›, column_tangent u hr hx i⟩
  · rw [hr]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [ν]
    split
    · simp [‹u i = 0›, columnWeight]
    · exact columnWeight_rankOne (u i)

end YauGap
