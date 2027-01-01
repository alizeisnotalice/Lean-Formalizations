module

public import Gap.Recovery.DisplacementPrimitive
public import Gap.Recovery.AnnulusNormalSource

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

theorem gradS_comp_real {v : ℝ → ℝ} {f : Amb n → ℝ}
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradS (v ∘ f) x = deriv v (f x) • gradS f x := by
  have hV := (hv.differentiable (by simp) (f x)).hasDerivAt
  have hF := (hf.differentiable (by simp) x).hasFDerivAt
  have hd := (hV.comp_hasFDerivAt x hF).fderiv
  apply ext_inner_right ℝ
  intro u
  rw [real_inner_smul_left, gradS, gradS, proj_inner_swap, proj_inner_swap,
    inner_gradient_left, inner_gradient_left, hd]
  rfl

theorem lapS_comp_real (hn : 0 < n) {v : ℝ → ℝ} {f : Amb n → ℝ}
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    lapS (v ∘ f) x =
      deriv (deriv v) (f x) * ‖gradS f x‖ ^ 2 + deriv v (f x) * lapS f x := by
  have hV := (contDiff_infty_iff_deriv.mp hv).2
  have he : gradS (v ∘ f) = fun x => deriv v (f x) • gradS f x :=
    funext (gradS_comp_real hv hf)
  unfold lapS
  rw [he, divS_scalar_mul_tangent (f := fun x => deriv v (f x)) (hV.comp hf) (contDiff_gradS hf)
    (show ⟪gradS f x,x⟫_ℝ = 0 from proj_tangent hn hx _)]
  change deriv v (f x) * divS (gradS f) x + ⟪gradS (deriv v ∘ f) x, gradS f x⟫_ℝ = _
  rw [gradS_comp_real hV hf, real_inner_smul_left, real_inner_self_eq_norm_sq, add_comm]

/-- Actual heat chain rule at a scaled positive time. In (M.30) one
uses the primitive centered at the undisplaced test value. -/
theorem displacement_heat_chain (hn : 0 < n) {v : ℝ → ℝ}
    {f ρ b : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * b x = -s * lapS f x)
    {r : ℝ} (hr : 0 < r) {y : Amb n} (hy : ‖y‖ = Real.sqrt n) :
    HasDerivAt (fun u => heatApply (kernel n) (u*t) (v ∘ f) y)
      (∫ x, kernel n (r*t) y x *
        (t * deriv (deriv v) (f x) * ‖gradS f x‖ ^ 2 - (t/s) * deriv v (f x) * (ρ x * b x))
        ∂round n) r := by
  have hT : HasDerivAt (fun u : ℝ => u*t) t r := by
    simpa using (hasDerivAt_id' r).mul_const t
  have ht' : 0 < r*t := mul_pos hr ht
  have hu := (roundHeat_derivative_source hn ht' hy (hv.comp hf)).comp r hT
  apply hu.congr_deriv
  change heatApply (kernel n) (r*t) (lapS (v ∘ f)) y * t = _
  rw [heatApply, ite_eq_right ht'.ne', ← integral_mul_const]
  apply integral_congr_ae
  apply (round_support n).mono
  intro x hx
  change kernel n (r*t) y x * lapS (v ∘ f) x * t =
    kernel n (r*t) y x *
      (t * deriv (deriv v) (f x) * ‖gradS f x‖ ^ 2 - (t/s) * deriv v (f x) * (ρ x * b x))
  rw [lapS_comp_real hn hv hf hx, hCharge x hx]
  field_simp
  ring

end YauGap.Recovery
