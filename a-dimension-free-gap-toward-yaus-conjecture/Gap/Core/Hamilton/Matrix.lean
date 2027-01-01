module
public import Gap.Core.Hamilton.Complement

/-! # The sharp matrix heat estimate in ambient tangent notation -/

@[expose] public noncomputable section
open Set
open scoped InnerProductSpace ContDiff
namespace YauGap.Heat
open YauGap.Geometry Hamilton
variable {n : ℕ} {t : ℝ} {x y : Amb n}

theorem profile_dgradient (hn : 0 < n) (ht : 0 < t) (x y u : Amb n) :
    fderiv ℝ (gradient (kernel n t x)) y u =
      (series n 0 2 t (coord x y) * ⟪axis x,u⟫_ℝ) • axis x := by
  let f := series n 0 1 t ∘ coord x
  have hf := ((series_smooth hn 0 1 ht).comp (coord_smooth x)).differentiable (by simp) y
  have he : gradient (kernel n t x) = fun z => f z • axis x := funext (profile_gradient hn ht x)
  rw [he,(hf.hasFDerivAt.smul_const (axis x)).fderiv]
  change (fderiv ℝ (series n 0 1 t ∘ coord x) y u) • axis x = _
  rw [← inner_gradient_left,gradient_coord_comp ((series_smooth hn 0 1 ht).differentiable (by simp)),
    (series_deriv_r hn 0 1 ht _).deriv,real_inner_smul_left]

theorem kernel_hessian_quadratic (hn : 0 < n) (ht : 0 < t) (x : Amb n)
    (hy : ‖y‖ = Real.sqrt n) (u : Amb n) :
    ⟪hessS (kernel n t x) y u,u⟫_ℝ =
      series n 0 2 t (coord x y)*⟪proj y (axis x),u⟫_ℝ ^ 2 +
        b (coord x y)/n * series n 0 1 t (coord x y)*‖proj y u‖ ^ 2 := by
  rw [hessS_apply hn hy (kernel_slice hn ht x),profile_dgradient hn ht,
    profile_gradient hn ht,map_smul,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,inner_proj_norm hn hy,← proj_inner_swap y (axis x),real_inner_comm (axis x) y]
  unfold b coord
  ring

theorem coord_direction_le (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n)
    (hy : ‖y‖ = Real.sqrt n) (u : Amb n) :
    ⟪proj y (axis x),u⟫_ℝ ^ 2 ≤ diffusion n (coord x y)*‖proj y u‖ ^ 2 := by
  rw [inner_proj_both hn hy,← coord_projected hn hx,inner_proj_norm hn hy,← mul_pow]
  exact (sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _)))

/-- The matrix inequality for the intrinsic logarithmic Hessian, written
with the positive density multiplied through. This version is valid at
coincident and antipodal points, and for all ambient representatives. -/
theorem hamilton (hn : 0 < n) (ht : 0 < t)
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) (u : Amb n) :
    ⟪gradS (kernel n t x) y,u⟫_ℝ ^ 2 / kernel n t x y ≤
      ⟪hessS (kernel n t x) y u,u⟫_ℝ + kernel n t x y/(2*t)*‖proj y u‖ ^ 2 := by
  rw [kernel_hessian_quadratic hn ht x hy,profile_gradS hn ht, real_inner_smul_left,mul_pow]
  exact contracted hn ht (coord_range hn hx hy) (sq_nonneg _) (sq_nonneg _)
    (coord_direction_le hn hx hy u)

end YauGap.Heat
