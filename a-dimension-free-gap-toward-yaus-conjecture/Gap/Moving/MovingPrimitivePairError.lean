module

public import Gap.Moving.TangentialHeatScore

@[expose] public noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Moving

/-- With a fixed stress at the receiving point, the cutoff test's
primitive-gradient error has exactly the two factors used in W19. -/
theorem moving_primitive_pair_error_sq {n : ℕ} {x u v : Amb n} {A : End n}
    (hA : Admissible x A) {s h h' C₀ D f : ℝ}
    (hs : 0 < s) (hf : 0 < f) (hC : 0 ≤ C₀) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (hf₀ : f ≤ C₀*s) (hh' : (h')^2 ≤ D*h) :
    ((h'/s)*(⟪A u,v⟫_ℝ-⟪A u,u⟫_ℝ))^2 ≤
      (D*C₀/s)*(h*⟪A u,u⟫_ℝ/f)*‖v-u‖^2 := by
  have hu : 0 ≤ ⟪A u,u⟫_ℝ := hA.2.2.1 _
  have hc : (⟪A u,v⟫_ℝ-⟪A u,u⟫_ℝ)^2 ≤ ⟪A u,u⟫_ℝ*‖v-u‖^2 := by
    rw [← inner_sub_right]
    have h := real_inner_mul_inner_self_le (A u) (v-u)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    have h' : ⟪A u,v-u⟫_ℝ^2 ≤ ‖A u‖^2*‖v-u‖^2 := by simpa only [sq] using h
    exact h'.trans (mul_le_mul_of_nonneg_right
      (admissible_quadratic_contraction hA u) (sq_nonneg _))
  have hcoef : (h'/s)^2 ≤ (D*h)/(s^2) := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right hh' (sq_nonneg _)
  have hF : D*h/(s^2)*⟪A u,u⟫_ℝ ≤ (D*C₀/s)*(h*⟪A u,u⟫_ℝ/f) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hs 2)).mp
    apply (mul_le_mul_iff_left₀ hf).mp
    have he₁ : D*h/s^2*⟪A u,u⟫_ℝ*s^2*f = D*h*⟪A u,u⟫_ℝ*f := by field_simp [hs.ne']
    have he₂ : D*C₀/s*(h*⟪A u,u⟫_ℝ/f)*s^2*f = D*h*⟪A u,u⟫_ℝ*(C₀*s) := by
      field_simp [hs.ne',hf.ne']
    rw [he₁,he₂]
    exact mul_le_mul_of_nonneg_left hf₀ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ (D*h/s^2)*(⟪A u,u⟫_ℝ*‖v-u‖^2) :=
      mul_le_mul hcoef hc (sq_nonneg _) (by positivity)
    _ = ((D*h/s^2)*⟪A u,u⟫_ℝ)*‖v-u‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (sq_nonneg _)

end YauGap.Moving
