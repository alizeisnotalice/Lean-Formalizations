module
public import Gap.Core.Heat.Coordinate

/-! # Spherical and stationary generators in the zonal coordinate -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap.Heat
open YauGap.Geometry
variable {n : ℕ} {x y : Amb n} {A : Amb n → End n} {f : ℝ → ℝ}

theorem gradient_coord_comp (hf : Differentiable ℝ f) (x y : Amb n) :
    gradient (f ∘ coord x) y = deriv f (coord x y) • axis x := by
  apply ext_inner_right ℝ
  intro u
  have h := (hf (coord x y)).hasDerivAt.comp_hasFDerivAt y
    ((coord_smooth x).differentiable (by simp) y).hasFDerivAt
  rw [inner_gradient_left,real_inner_smul_left]
  have he := DFunLike.congr_fun h.fderiv u
  change fderiv ℝ (f ∘ coord x) y u = deriv f (coord x y) * fderiv ℝ (coord x) y u at he
  rw [he,← inner_gradient_left, coord_grad]

theorem Lop_zonal (hn : 0 < n) (x : Amb n) (hy : ‖y‖ = Real.sqrt n) (hA : Admissible y (A y))
    (hf : ContDiff ℝ ∞ f) :
    Lop A (f ∘ coord x) y =
      deriv f (coord x y) * (coord x y - 1/2) -
        deriv (deriv f) (coord x y) * ⟪A y (axis x),axis x⟫_ℝ := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hg : gradS (f ∘ coord x) = fun z => deriv f (coord x z) • gradS (coord x) z := by
    funext z
    rw [gradS,gradient_coord_comp (hf.differentiable (by simp)),map_smul,gradS,coord_grad]
  have h := stress_product_grad (coord x) (deriv f ∘ coord x) (coord_smooth x)
    (hd.comp (coord_smooth x)) hA
  rw [coord_grad,gradient_coord_comp (hd.differentiable (by simp)),
    real_inner_smul_right, coord_Lop hn x hy hA] at h
  rw [Lop,hessS,trace_covD_stress hA,hg]
  exact (congrArg Neg.neg h).trans (neg_sub _ _)

theorem lap_zonal (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    (hf : ContDiff ℝ ∞ f) :
    lapS (f ∘ coord x) y =
      diffusion n (coord x y) * deriv (deriv f) (coord x y) +
        drift n (coord x y) * deriv f (coord x y) := by
  have h := Lop_zonal hn x hy (isotropicStress_admissible hn hy) hf
  rw [isotropic_Lop hn hy, isotropicStress, smul_apply, real_inner_smul_left,
    coord_projected hn hx] at h
  unfold drift
  field_simp at h ⊢
  linear_combination -h

theorem profile_equation (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    {t : ℝ} (ht : 0 < t) :
    lapS (profile n t ∘ coord x) y = series n 1 0 t (coord x y) := by
  have hd (b : ℕ) : deriv (series n 0 b t) = series n 0 (b+1) t :=
    funext fun r => (series_deriv_r hn 0 b ht r).deriv
  rw [profile, lap_zonal hn hx hy (series_smooth hn _ _ ht),hd,hd]
  exact series_equation hn ht _

theorem lap_power (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    (j : ℕ) : lapS (power n j ∘ coord x) y = jump n (powerJet n 0 (coord x y)) j := by
  have hs : ContDiff ℝ ∞ (power n j) := contDiff_const.mul (contDiff_id.pow j)
  have hd (b : ℕ) : deriv (fun r => powerJet n b r j) = fun r => powerJet n (b+1) r j :=
    funext fun r => (powerJet_deriv n b j r).deriv
  have he : deriv (power n j) = fun r => powerJet n 1 r j := by
    simpa only [powerJet_zero] using hd 0
  rw [lap_zonal hn hx hy hs,he,hd 1]
  exact powerJet_equation n _ _

end YauGap.Heat
