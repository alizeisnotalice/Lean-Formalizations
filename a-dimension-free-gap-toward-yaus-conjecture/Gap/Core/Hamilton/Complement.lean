module
public import Gap.Core.Hamilton.Contraction
public import Gap.Geometry.TensorPairing

/-! # Hamilton inequality tested against a complementary stress -/

@[expose] public noncomputable section
open Set
open scoped InnerProductSpace ContDiff
namespace YauGap.Heat
open YauGap.Geometry Hamilton
variable {n : ℕ} {t : ℝ} {x y : Amb n} {A : Amb n → End n}

theorem complement_axis (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (y : Amb n) (A : Amb n → End n) :
    ⟪complement A y (axis x),axis x⟫_ℝ =
      diffusion n (coord x y) - ⟪A y (axis x),axis x⟫_ℝ := by
  change ⟪proj y (axis x) - A y (axis x),axis x⟫_ℝ = _
  rw [inner_sub_left,coord_projected hn hx]

theorem complement_kernel_score (hn : 0 < n) (ht : 0 < t) (x : Amb n)
    (hy : ‖y‖ = Real.sqrt n) (hA : Admissible y (A y)) :
    ⟪complement A y (gradS (kernel n t x) y),gradS (kernel n t x) y⟫_ℝ =
      series n 0 1 t (coord x y) ^ 2 * ⟪complement A y (axis x),axis x⟫_ℝ := by
  have hz : complement A y y = 0 := by
    change proj y y - A y y = 0
    rw [proj_position_zero hn hy,hA.1,sub_zero]
  have he : complement A y (proj y (axis x)) = complement A y (axis x) :=
    DFunLike.congr_fun (comp_proj_of_annihilates hz) _
  rw [profile_gradS hn ht,map_smul,real_inner_smul_left,real_inner_smul_right,he,
    complement_symmetric hA,he,← complement_symmetric hA]
  ring

theorem complement_kernel_lap (hn : 0 < n) (ht : 0 < t)
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) (hA : Admissible y (A y)) :
    lapS (kernel n t x) y + Lop A (kernel n t x) y =
      series n 0 2 t (coord x y) * ⟪complement A y (axis x),axis x⟫_ℝ +
        b (coord x y)/n * series n 0 1 t (coord x y) := by
  have hd (k : ℕ) : deriv (series n 0 k t) = series n 0 (k+1) t :=
    funext fun r => (series_deriv_r hn 0 k ht r).deriv
  change lapS (series n 0 0 t ∘ coord x) y + Lop A (series n 0 0 t ∘ coord x) y = _
  rw [complement_axis hn hx, lap_zonal hn hx hy (series_smooth hn _ _ ht),
    Lop_zonal hn x hy hA (series_smooth hn _ _ ht),hd,hd]
  simp only [Nat.reduceAdd,drift,b]
  field_simp
  ring

theorem complement_score_le (hn : 0 < n) (ht : 0 < t)
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) (hA : Admissible y (A y)) :
    ⟪complement A y (gradS (kernel n t x) y),gradS (kernel n t x) y⟫_ℝ / kernel n t x y ≤
      lapS (kernel n t x) y + Lop A (kernel n t x) y + kernel n t x y / (2*t) := by
  rw [complement_kernel_score hn ht x hy hA,complement_kernel_lap hn ht hx hy hA]
  have hq : ⟪complement A y (axis x),axis x⟫_ℝ ≤ diffusion n (coord x y)*1 := by
    rw [complement_axis hn hx,mul_one]
    exact sub_le_self _ (hA.2.2.1 _)
  simpa only [mul_one,kernel] using
    contracted hn ht (coord_range hn hx hy) zero_le_one (complement_pos hn hy hA _) hq

theorem complement_lower (hn : 0 < n) (ht : 0 < t)
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) (hA : Admissible y (A y)) :
    -(kernel n t x y / (2*t)) ≤ lapS (kernel n t x) y + Lop A (kernel n t x) y := by
  exact neg_le_iff_add_nonneg.mpr ((div_nonneg (complement_pos hn hy hA _)
    (kernel_positive hn ht hx hy).le).trans (complement_score_le hn ht hx hy hA))

end YauGap.Heat
