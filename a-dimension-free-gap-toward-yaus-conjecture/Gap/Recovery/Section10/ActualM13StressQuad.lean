module
public import Gap.Endpoint.OverlapStressCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open Geometry MeasureTheory Set InnerProductSpace Endpoint
open scoped InnerProductSpace ENNReal

variable {n : ℕ}

/-- Physical stress energy of the difference, with no ellipticity lower bound. -/
theorem stress_difference_quad_le {A : End n}
    (hSym : ∀ u v, ⟪A u,v⟫_ℝ = ⟪u,A v⟫_ℝ)
    (hPos : ∀ u, 0 ≤ ⟪A u,u⟫_ℝ) (v w : Amb n) :
    ⟪A (v-w),v-w⟫_ℝ ≤ 2*(⟪A v,v⟫_ℝ+⟪A w,w⟫_ℝ) := by
  have h := hPos (v+w)
  simp only [map_add,inner_add_left,inner_add_right] at h
  simp only [map_sub,inner_sub_left,inner_sub_right]
  linarith only [h]

/-- The physical first mixed charge, exactly factoring the square cutoff
denominator, including the zero-weight locus. -/
theorem stress_mixed_weighted_le {A : End n}
    (hSym : ∀ u v, ⟪A u,v⟫_ℝ = ⟪u,A v⟫_ℝ)
    (hPos : ∀ u, 0 ≤ ⟪A u,u⟫_ℝ) {W : ℝ} (hW : 0 ≤ W)
    (u v : Amb n) (hZero : W=0 → u=0) :
    |⟪u,A v⟫_ℝ| ≤
      Real.sqrt (⟪A u,u⟫_ℝ/W)*Real.sqrt (W*⟪A v,v⟫_ℝ) := by
  by_cases hz : W=0
  · simp [hz,hZero hz]
  · have hp : 0 < W := lt_of_le_of_ne hW (Ne.symm hz)
    rw [←hSym]
    refine (stress_inner_abs_le_sqrt hSym hPos u v).trans_eq ?_
    rw [Real.sqrt_div (hPos u),Real.sqrt_mul hW]
    field_simp [Real.sqrt_ne_zero'.mpr hp]

end YauGap.Recovery
