module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace YauGap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem bilinear_quadratic_CS (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hS : ∀ x y, B x y = B y x) (hPos : ∀ x, 0 ≤ B x x) (u v : V) :
    (B u v)^2 ≤ B u u * B v v := by
  have h (t : ℝ) : 0 ≤ B v v * (t*t) + (2*B u v)*t + B u u := by
    have hp := hPos (u+t • v)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hS v u] at hp
    nlinarith only [hp]
  have hdisc := discrim_le_zero h
  unfold discrim at hdisc
  nlinarith only [hdisc]

theorem quadraticSeminorm_add (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hS : ∀ x y, B x y = B y x) (hPos : ∀ x, 0 ≤ B x x) (u v : V) :
    Real.sqrt (B (u+v) (u+v)) ≤ Real.sqrt (B u u) + Real.sqrt (B v v) := by
  have hCS := Real.sqrt_le_sqrt (bilinear_quadratic_CS B hS hPos u v)
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (hPos u)] at hCS
  have h1 := (le_abs_self (B u v)).trans hCS
  apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  simp only [map_add,LinearMap.add_apply,hS v u]
  nlinarith only [h1,Real.sq_sqrt (hPos u),Real.sq_sqrt (hPos v)]

theorem quadraticSeminorm_smul (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (r : ℝ) (u : V) :
    Real.sqrt (B (r • u) (r • u)) = ‖r‖ * Real.sqrt (B u u) := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs,Real.norm_eq_abs]

/-- The seminorm associated to a real symmetric positive semidefinite
bilinear form. -/
noncomputable def quadraticSeminorm (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hS : ∀ x y, B x y = B y x) (hPos : ∀ x, 0 ≤ B x x) : Seminorm ℝ V :=
  Seminorm.of (fun x ↦ Real.sqrt (B x x)) (quadraticSeminorm_add B hS hPos) (quadraticSeminorm_smul B)

theorem seminorm_weighted_sum_bound (N : Seminorm ℝ V) (e u v w z y : V)
    (a b c : ℝ) (he : N e = 1) (hu : N u ≤ a) (hv : N v ≤ b)
    (hw : N w ≤ c) (hz : N z ≤ N u) (hy : N y ≤ N z) :
    N (e + (u + (2 : ℝ) • v + w) + z + y) ≤ 1 + 3*a + 2*b + c := by
  have hI := map_add_le_add N (u + (2 : ℝ) • v) w
  have hJ := map_add_le_add N u ((2 : ℝ) • v)
  have hK := map_add_le_add N e (u + (2 : ℝ) • v + w)
  have hL := map_add_le_add N (e + (u + (2 : ℝ) • v + w)) z
  have hM := map_add_le_add N (e + (u + (2 : ℝ) • v + w) + z) y
  rw [map_smul_eq_mul,Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hJ
  linarith only [he,hu,hv,hw,hz,hy,hI,hJ,hK,hL,hM]

theorem seminorm_resolvent_polynomial_bound (N : Seminorm ℝ V) (P : V →ₗ[ℝ] V)
    (hP : ∀ w, N (P w) ≤ N w) (w : V) :
    N (w + (2 : ℝ) • P w - (4 : ℝ) • P (P w)) ≤ 7 * N w := by
  have h₁ := map_sub_le_add N (w + (2 : ℝ) • P w) ((4 : ℝ) • P (P w))
  have h₂ := map_add_le_add N w ((2 : ℝ) • P w)
  have h₃ := hP (P w)
  have h₄ := hP w
  rw [map_smul_eq_mul,Real.norm_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)] at h₁
  rw [map_smul_eq_mul,Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h₂
  linarith only [h₁,h₂,h₃,h₄]

end YauGap
