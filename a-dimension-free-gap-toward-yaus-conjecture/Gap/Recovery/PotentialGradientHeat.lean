module

public import Gap.Recovery.DisplacementMoment
public import Gap.Angular.ScalarChargeHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving Endpoint
open scoped Topology ContDiff InnerProductSpace

variable {n : ℕ}

/-- True round volume L² gradient regularization. The pointwise
conditional-variance inequality supplies the gain at the actual time. -/
theorem round_heat_gradL2_smoothing (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, ‖gradS (heatApply (kernel n) t f) x‖^2 ∂round n) ≤
      (2*t)⁻¹*(∫ x, f x^2 ∂round n) := by
  let P := heatApply (kernel n) t
  let F := fun y => f y^2
  have hF : ContDiff ℝ ∞ F := hf.pow 2
  have hfP : ContDiff ℝ ∞ (P f) := (heat_solves hn hf).2.1 t ht
  have hFP : ContDiff ℝ ∞ (P F) := (heat_solves hn hF).2.1 t ht
  have hMean :
      (∫ x, P F x ∂round n) = ∫ x, F x ∂round n := by
    have he : (∫ x, P F x ∂round n) =
        ∫ x, scalarRotationHeat hn (Real.toNNReal t) F x ∂round n :=
      integral_congr_ae ((round_support n).mono fun x hx =>
        (scalarRotationHeat_eq_heatApply hn ht hF.continuous hx).symm)
    exact he.trans (scalarRotationHeat_mean hn _ hF.continuous)
  have hG : Integrable (fun x => ‖gradS (P f) x‖^2) (round n) :=
    round_integrable_of_continuous ((contDiff_gradS hfP).continuous.norm.pow 2)
  have hI := integral_mono_ae (hG.const_mul (2*t))
    (round_integrable_of_continuous hFP.continuous) ((round_support n).mono fun x hx => by
      have he := round_heat_pointwise_gradient_variance hn ht hf hx
      change 2*t*‖gradS (P f) x‖^2 ≤ P F x
      exact he.trans (sub_le_self _ (sq_nonneg _)))
  rw [integral_const_mul,hMean] at hI
  have h2t : 0 < 2*t := by positivity
  rw [inv_mul_eq_div,le_div_iff₀ h2t]
  simpa only [mul_comm] using hI

/-- The three equal heat segments in the first estimate of (M.33): leave
source smoothing at the first segment, regularize the gradient at the
second, and use the true transported observation density at the third. -/
theorem round_weighted_potential_heat_three_parts (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {l r D : ℝ} (hl : 0 < l) (hr : 0 < r) (hD₀ : 0 ≤ D)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → (∫ y, kernel n (r+l) y x ∂μ) ≤ D) :
    (∫ y, heatApply (kernel n) r
      (fun x => ‖gradS (heatApply (kernel n) (3*l) f) x‖^2) y ∂μ) ≤
      (D/(2*l))*(∫ x, (heatApply (kernel n) l f x)^2 ∂round n) := by
  let P := heatApply (kernel n)
  let F := P l f
  let U := P l F
  let W := P l U
  let G := fun x => ‖gradS U x‖^2
  let B := fun x => ‖gradS (P (3*l) f) x‖^2
  have hK := actual_heat_kernel hn
  have hLap := joint_laplacian hn
  have hF : ContDiff ℝ ∞ F := (heat_solves hn hf).2.1 l hl
  have hU : ContDiff ℝ ∞ U := (heat_solves hn hF).2.1 l hl
  have hW : ContDiff ℝ ∞ W := (heat_solves hn hU).2.1 l hl
  have hG : ContDiff ℝ ∞ G := by
    have he := ContDiff.inner ℝ (contDiff_gradS hU) (contDiff_gradS hU)
    simpa only [real_inner_self_eq_norm_sq] using he
  have hLong := (heat_solves hn hf).2.1 (3*l) (by positivity)
  have hB : ContDiff ℝ ∞ B := by
    have he := ContDiff.inner ℝ (contDiff_gradS hLong) (contDiff_gradS hLong)
    simpa only [real_inner_self_eq_norm_sq] using he
  have hW₂ (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : P (3*l) f x = W x := by
    have h₁ := round_heatKernel_semigroup_smooth hn hK hLap hf hl (add_pos hl hl) hx
    have h₂ := round_heatKernel_semigroup_smooth hn hK hLap hF hl hl hx
    change P ((l+l)+l) f x = P (l+l) F x at h₁
    change P (l+l) F x = W x at h₂
    rw [show 3*l = (l+l)+l by ring]
    exact h₁.trans h₂
  have hGrad (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : B x ≤ P l G x := by
    have hE := gradS_eqOn_round hn hLong hW hW₂ hx
    change ‖gradS (P (3*l) f) x‖^2 ≤ _
    rw [hE]
    exact round_heat_grad_square hn hl hU hx
  have hPt (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : P r B y ≤ P (r+l) G y := by
    change P r B y ≤ heatApply (kernel n) (r+l) G y
    rw [round_heatKernel_semigroup_smooth hn hK hLap hG hl hr hy]
    exact round_heat_apply_mono hn hr.le hB.continuous
      ((heat_solves hn hG).2.1 l hl).continuous hGrad hy
  have hInt B' (hB' : ContDiff ℝ ∞ B') (s : ℝ) (hs : 0 < s) : Integrable (P s B') μ :=
    (memLp_roundSupport hμ ((heat_solves hn hB').2.1 s hs).continuous).integrable (by norm_num)
  have hUpper := integral_mono_ae (hInt B hB r hr) (hInt G hG (r+l) (add_pos hr hl)) (hμ.mono hPt)
  have hDensity := integral_heat_on_supported_le hn hμ hG.continuous
    (fun x _ => sq_nonneg ‖gradS U x‖) (add_pos hr hl) hD
  have hSmooth := round_heat_gradL2_smoothing hn hl hF
  exact hUpper.trans (hDensity.trans ((mul_le_mul_of_nonneg_left hSmooth hD₀).trans_eq (by
    rw [div_eq_mul_inv,mul_assoc])))

end YauGap.Recovery
