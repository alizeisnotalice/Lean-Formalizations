module

public import Gap.Moving.MovingPrimitivePairError
public import Gap.Moving.ObstacleForcing
public import Gap.Moving.PositiveIntegralSquare

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

/-- The actual factor paid by differentiating the positive primitive
profile is controlled by the time-identity gradient budget. -/
theorem moving_profile_stress_cost {n : ℕ} {x dV : Amb n} {A : End n}
    (hA : Admissible x A) {s h h' D C v : ℝ}
    (hs : 0 < s) (hv : 0 < v) (hC : 0 ≤ C) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (hvC : v ≤ C*s) (hh' : (h')^2 ≤ D*h) :
    s*⟪A ((h'/s) • dV),(h'/s) • dV⟫_ℝ ≤ (D*C)*(h*⟪A dV,dV⟫_ℝ/v) := by
  have hQ := hA.2.2.1 dV
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  apply (mul_le_mul_iff_right₀ (mul_pos hs hv)).mp
  have he : s * v * (s * (h' / s * (h' / s * ⟪A dV, dV⟫_ℝ))) =
      (h')^2*⟪A dV,dV⟫_ℝ*v := by field_simp [hs.ne']
  have he' : s*v*(D*C*(h*⟪A dV,dV⟫_ℝ/v)) = D*h*⟪A dV,dV⟫_ℝ*(C*s) := by
    field_simp [hv.ne']
  rw [he,he']
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh' hQ) hvC hv.le (by positivity)

/-- The stress product with the derivative of the original obstacle
weight factors through the corresponding relative energy. -/
theorem moving_original_weight_mixed_cost_sq {n : ℕ} {x dW dV : Amb n} {A : End n}
    (hA : Admissible x A) {h W : ℝ} (hh : 0 ≤ h) (hW : 0 ≤ W) (hZero : W = 0 → dW = 0) :
    (h*⟪A dW,dV⟫_ℝ)^2 ≤
      (h*(⟪A dW,dW⟫_ℝ/W))*(h*W*⟪A dV,dV⟫_ℝ) := by
  by_cases hW₀ : W = 0
  · simp [hZero hW₀,hW₀]
  have hSym (u v : Amb n) :
      ⟪A u,(ContinuousLinearMap.id ℝ (Amb n)) v⟫_ℝ =
        ⟪A v,(ContinuousLinearMap.id ℝ (Amb n)) u⟫_ℝ := by
    simp only [ContinuousLinearMap.id_apply]
    exact (real_inner_comm _ _).trans (hA.2.1 _ _).symm
  have hQ (u : Amb n) : 0 ≤ ⟪A u,(ContinuousLinearMap.id ℝ (Amb n)) u⟫_ℝ := hA.2.2.1 _
  have hC := form_cauchy_schwarz (ContinuousLinearMap.id ℝ (Amb n)) A hSym hQ dW dV
  simp only [ContinuousLinearMap.id_apply] at hC
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hC (sq_nonneg _)).trans_eq ?_
  field_simp [hW₀]

/-- The error in the original-weight part of the mixed term uses the
unweighted primitive gradient error, with the same relative obstacle
energy and receiving mass. -/
theorem moving_original_weight_mixed_error_sq {n : ℕ} {x dW dV dJ : Amb n} {A : End n}
    (hA : Admissible x A) {h W : ℝ} (hh : 0 ≤ h) (hW : 0 ≤ W) (hZero : W = 0 → dW = 0) :
    (h*(⟪A dW,dJ⟫_ℝ-⟪A dW,dV⟫_ℝ))^2 ≤
      (h*(⟪A dW,dW⟫_ℝ/W))*(h*W*‖dJ-dV‖^2) := by
  by_cases hW₀ : W = 0
  · simp [hZero hW₀,hW₀]
  have hQ := hA.2.2.1 dW
  rw [← inner_sub_right,mul_pow]
  have hCS := real_inner_mul_inner_self_le (A dW) (dJ-dV)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hCS
  have h' : ⟪A dW,dJ-dV⟫_ℝ^2 ≤ ‖A dW‖^2*‖dJ-dV‖^2 := by simpa only [sq] using hCS
  calc
    _ ≤ h^2*(⟪A dW,dW⟫_ℝ*‖dJ-dV‖^2) :=
      mul_le_mul_of_nonneg_left (h'.trans
        (mul_le_mul_of_nonneg_right (admissible_quadratic_contraction hA dW) (sq_nonneg _)))
        (sq_nonneg _)
    _ = _ := by field_simp [hW₀]

/-- The original-weight term factors through the normalized weight
derivative and the sum of the time-identity energy and primitive error. -/
theorem moving_normalized_weight_mixed_sq {n : ℕ} {x w u j : Amb n} {A : End n}
    (hA : Admissible x A) {h v s C : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 < v) (hvC : v ≤ C*s) :
    (h*⟪A w,j⟫_ℝ)^2 ≤
      ⟪A w,w⟫_ℝ*(2*C*s*(h*⟪A u,u⟫_ℝ/v)+2*‖u-j‖^2) := by
  have hSym (u v : Amb n) :
      ⟪A u,(ContinuousLinearMap.id ℝ (Amb n)) v⟫_ℝ =
        ⟪A v,(ContinuousLinearMap.id ℝ (Amb n)) u⟫_ℝ := by
    simp only [ContinuousLinearMap.id_apply]
    exact (real_inner_comm _ _).trans (hA.2.1 _ _).symm
  have hQ (u : Amb n) : 0 ≤ ⟪A u,u⟫_ℝ := hA.2.2.1 _
  have hCS := form_cauchy_schwarz (ContinuousLinearMap.id ℝ (Amb n)) A hSym hQ w j
  simp only [ContinuousLinearMap.id_apply] at hCS
  have hU : ⟪A j,j⟫_ℝ ≤ 2*⟪A u,u⟫_ℝ+2*‖u-j‖^2 := by
    have h2 : ⟪A j,j⟫_ℝ ≤ 2*⟪A u,u⟫_ℝ+2*⟪A (j-u),j-u⟫_ℝ := by
      have he := hQ ((2:ℝ) • u-j)
      rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right] at he
      rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right]
      linarith only [he]
    have hN := hA.2.2.2.1 (j-u)
    rw [norm_sub_rev] at hN
    exact h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 2)) _)
  have hD : h*⟪A u,u⟫_ℝ ≤ C*s*(h*⟪A u,u⟫_ℝ/v) := by
    have h₀ : 0 ≤ h*⟪A u,u⟫_ℝ/v := div_nonneg (mul_nonneg hh.1 (hQ _)) hv.le
    calc
      _ = (h*⟪A u,u⟫_ℝ/v)*v := (div_mul_cancel₀ _ hv.ne').symm
      _ ≤ (h*⟪A u,u⟫_ℝ/v)*(C*s) := mul_le_mul_of_nonneg_left hvC h₀
      _ = _ := mul_comm _ _
  rw [mul_pow]
  have hSq : h^2 ≤ h := by
    rw [pow_two]
    exact mul_le_of_le_one_right hh.1 hh.2
  calc
    _ ≤ h * (⟪A w,w⟫_ℝ*⟪A j,j⟫_ℝ) :=
      (mul_le_mul_of_nonneg_left hCS (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hSq (mul_nonneg (hQ _) (hQ _)))
    _ = ⟪A w,w⟫_ℝ*(h*⟪A j,j⟫_ℝ) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (hQ _)
      have h' := mul_le_mul_of_nonneg_left hU hh.1
      have hE := mul_le_of_le_one_left (sq_nonneg ‖u-j‖) hh.2
      linarith only [h',hD,hE]

end YauGap.Moving
