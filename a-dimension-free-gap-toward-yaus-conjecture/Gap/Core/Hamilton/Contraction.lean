module
public import Gap.Core.Hamilton.Barrier
public import Gap.Core.Heat.Kernel

/-! # From logarithmic eigenvalue bounds to nonnegative contractions -/

@[expose] public noncomputable section
open Set
open scoped InnerProductSpace ContDiff
namespace YauGap.Heat.Hamilton
open YauGap.Geometry
variable {n : ℕ} {t r z d : ℝ}

theorem interpolate (hn : 0 < n) (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hz' : z ≤ diffusion n r*d) :
    -(n:ℝ)/(2*t)*d ≤ p n t r*((n:ℝ)*z) + b r*w n t r*d := by
  obtain ⟨hH,hW⟩ := eigenvalue_bounds hn ht hr
  have hn' : 0 < (n:ℝ) := by positivity
  have hzu : (n:ℝ)*z ≤ a r*d := by
    rw [diffusion,div_mul_eq_mul_div,le_div_iff₀ hn',mul_comm z] at hz'
    exact hz'
  rcases le_total (p n t r) 0 with hp|hp
  · unfold H at hH
    linarith only [mul_le_mul_of_nonneg_right hH hd,mul_le_mul_of_nonpos_left hzu hp]
  · unfold W at hW
    exact le_add_of_nonneg_of_le (mul_nonneg hp (mul_nonneg hn'.le hz))
      (mul_le_mul_of_nonneg_right hW hd)

theorem contracted (hn : 0 < n) (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hz' : z ≤ diffusion n r*d) :
    series n 0 1 t r ^ 2*z / profile n t r ≤
       series n 0 2 t r*z + b r/n*series n 0 1 t r*d + profile n t r/(2*t)*d := by
  have hi := interpolate hn ht hr hd hz hz'
  have ht0 : 0 < series n 0 0 t r := profile_pos hn ht hr.1
  have hn' : 0 < (n:ℝ) := by positivity
  unfold p w R at hi
  unfold profile
  field_simp at hi ⊢
  linarith only [hi]

theorem profile_gradient (hn : 0 < n) (ht : 0 < t) (x y : Amb n) :
    gradient (kernel n t x) y = series n 0 1 t (coord x y) • axis x := by
  change gradient (profile n t ∘ coord x) y = _
  rw [profile,gradient_coord_comp ((series_smooth hn 0 0 ht).differentiable (by simp)),
    (series_deriv_r hn 0 0 ht _).deriv]

theorem profile_gradS (hn : 0 < n) (ht : 0 < t) (x y : Amb n) :
    gradS (kernel n t x) y = series n 0 1 t (coord x y) • proj y (axis x) := by
  rw [gradS,profile_gradient hn ht,map_smul]

end YauGap.Heat.Hamilton
