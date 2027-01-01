module
public import Gap.Geometry.ChargeExtension
public import Gap.Geometry.RoundHessian
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Exact scalar chain rules on the radius-√n sphere -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology
namespace YauGap.Entropy
open YauGap.Geometry
variable {n : ℕ} {x : Amb n} {f g h : Amb n → ℝ}

theorem grad_comp {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n)
    {D : ℝ} (hd : HasDerivAt φ D (f x)) :
    gradS (fun y => φ (f y)) x = D • gradS f x := by
  have he : gradient (φ ∘ f) x = D • gradient f x := by
    apply ext_inner_right ℝ
    intro u
    rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left]
    exact DFunLike.congr_fun
      (hd.comp_hasFDerivAt x (hf.differentiable (by simp) x).hasFDerivAt).fderiv u
  change proj x (gradient (φ ∘ f) x) = _
  rw [he,map_smul]
  rfl

theorem lap_factor (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (he : ∀ z, gradS g z = h z • gradS f z) :
    lapS g x = h x * lapS f x + ⟪gradS f x,gradS h x⟫_ℝ := by
  have ha : 0 < (n:ℝ) / (n+1) := by positivity
  have hc := stress_product_grad f h hf hh (isotropicStress_admissible hn hx)
  rw [← show gradS g = fun z => h z • gradS f z from funext he,
    isotropic_stressDivTest hn hx,isotropic_Lop hn hx,isotropicStress,smul_apply,
    real_inner_smul_left,inner_proj_both hn hx] at hc
  apply mul_left_cancel₀ ha.ne'
  unfold lapS gradS at hc ⊢
  linear_combination hc

theorem grad_square (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradS (fun z => f z ^ 2) x = (2*f x) • gradS f x := by
  exact grad_comp (φ := fun r => r^2) hf x (by simpa using! (hasDerivAt_id' (f x)).pow 2)

theorem lap_square (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hf : ContDiff ℝ ∞ f) :
    lapS (fun z => f z ^ 2) x = 2*f x*lapS f x + 2*‖gradS f x‖^2 := by
  have h : gradS (fun z => 2*f z) x = (2:ℝ) • gradS f x :=
    grad_comp (φ := fun r => 2*r) hf x (by simpa using! (hasDerivAt_id' (f x)).const_mul 2)
  rw [lap_factor (h := fun z => 2*f z) hn hx hf (contDiff_const.mul hf) (grad_square hf),h,real_inner_smul_right,
    real_inner_self_eq_norm_sq]

theorem grad_log (hf : ContDiff ℝ ∞ f) (hpos : 0 < f x) :
    gradS (fun z => Real.log (f z)) x = (f x)⁻¹ • gradS f x :=
  grad_comp hf x (Real.hasDerivAt_log hpos.ne')

theorem lap_log (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z, 0 < f z) :
    lapS (fun z => Real.log (f z)) x = lapS f x / f x - ‖gradS f x‖^2 / f x ^ 2 := by
  have h : gradS (fun z => (f z)⁻¹) x = (-1 / (f x)^2) • gradS f x :=
    grad_comp (φ := fun r => r⁻¹) hf x (by simpa using! (hasDerivAt_id' (f x)).inv (hp x).ne')
  change gradS f⁻¹ x = _ at h
  rw [lap_factor hn hx hf (hf.inv fun z => (hp z).ne') (fun z => grad_log hf (hp z)),
    h,real_inner_smul_right,real_inner_self_eq_norm_sq,Pi.inv_apply]
  ring

theorem grad_power (hf : ContDiff ℝ ∞ f) (hpos : 0 < f x) (a : ℝ) :
    gradS (fun z => f z ^ a) x = (a*f x^(a-1)) • gradS f x :=
  grad_comp (φ := fun z => z^a) hf x (Real.hasDerivAt_rpow_const (Or.inl hpos.ne'))

end YauGap.Entropy
