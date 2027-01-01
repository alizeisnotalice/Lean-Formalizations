module

public import Gap.Geometry.CommonLocalTensorTimeBudget
public import Gap.Core.Transport.CutMeasure

/-! # The common Fisher budget after multiplication by a square cutoff -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

theorem stress_energy_two_term {L : End n} (hL : ∀ z, 0 ≤ ⟪L z,z⟫_ℝ)
    (u v : Amb n) (a b : ℝ) :
    ⟪L (a • u+b • v),a • u+b • v⟫_ℝ ≤ 2*a^2*⟪L u,u⟫_ℝ+2*b^2*⟪L v,v⟫_ℝ := by
  have h := hL (a • u-b • v)
  simp only [map_sub,map_add,map_smul,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right] at h ⊢
  linarith

/-- Division by the square cutoff leaves the original Fisher cost and the
squared derivative of the cutoff root. -/
theorem square_cutoff_fisher {L : End n} (hL : ∀ z, 0 ≤ ⟪L z,z⟫_ℝ)
    {W a : ℝ} (hW : 0 ≤ W) (ha : |a| ≤ 1) (u v : Amb n) :
    let d := (a^2) • u+W • ((2*a) • v)
    ⟪L d,d⟫_ℝ/(W*a^2) ≤ 2*(⟪L u,u⟫_ℝ/W)+8*W*⟪L v,v⟫_ℝ := by
  intro d
  by_cases hp : 0 < W*a^2
  · have hw : 0 < W := pos_of_mul_pos_left hp (sq_nonneg _)
    have ha₂ : 0 < a^2 := pos_of_mul_pos_right hp hW
    have h₀ : a^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
    have he : d = (a^2) • u+(W*(2*a)) • v := by dsimp [d]; rw [smul_smul]
    have h := (div_le_div_of_nonneg_right (stress_energy_two_term hL u v (a^2) (W*(2*a))) hp.le)
    rw [← he] at h
    suffices h' : (2*(a^2)^2*⟪L u,u⟫_ℝ+2*(W*(2*a))^2*⟪L v,v⟫_ℝ)/(W*a^2) =
        2*a^2*(⟪L u,u⟫_ℝ/W)+8*W*⟪L v,v⟫_ℝ by
      rw [h'] at h
      have hA : 2*a^2 ≤ 2 := by linarith only [h₀]
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hA (div_nonneg (hL u) hw.le)) le_rfl)
    have ha₀ : a ≠ 0 := fun h => by simp [h] at ha₂
    field_simp [hw.ne',ha₀]
    ring
  · have h0 : W*a^2 = 0 := le_antisymm (le_of_not_gt hp) (mul_nonneg hW (sq_nonneg _))
    rw [h0,div_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg (hL _) hW))
      (mul_nonneg (mul_nonneg (by norm_num) hW) (hL _))

end YauGap.Geometry
