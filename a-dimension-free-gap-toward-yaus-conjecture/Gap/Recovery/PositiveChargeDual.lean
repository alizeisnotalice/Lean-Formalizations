module

public import Gap.Recovery.PoissonGradientDual
public import Gap.Recovery.SingleTimeTrace

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-- The signed scalar charge under a positive heat majorant has the
scale-l negative Sobolev bound used in (M.38). -/
theorem round_charge_dual_of_positive_heat (hn : 0 < n)
    {ρ V G : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hG : Continuous G)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ V x)
    {C l B : ℝ} (hC : 0 ≤ C) (hl : 0 < l) (hB : 0 ≤ B)
    (hDom : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |G x| ≤ C*V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B)
    {w : Amb n → ℝ} (hw : ContDiff ℝ ∞ w) :
    (∫ x, (ρ x*G x)*w x ∂round n)^2 ≤
      C^2*(∫ x, V x ∂weighted ρ)*(B/(1-Real.exp (-1))) *
        ∫ x, l⁻¹*w x^2 + ‖gradS w x‖^2 ∂round n := by
  let τ := weighted ρ
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let f := fun x => Real.sqrt (V x)
  let g := fun x => f x*w x
  have hf : Continuous f := hV.sqrt
  have hg : Continuous g := hf.mul hw.continuous
  have hfL : MemLp f 2 τ := memLp_roundSupport h.2.2.1.2.1 hf
  have hgL : MemLp g 2 τ := memLp_roundSupport h.2.2.1.2.1 hg
  have hW : (∫ x, (ρ x*G x)*w x ∂round n) = ∫ x, G x*w x ∂τ := by
    rw [weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_assoc _ _ _
  have hAbs := abs_integral_le_integral_abs (μ := τ) (f := fun x => G x*w x)
  have hDom' : (∫ x, |G x*w x| ∂τ) ≤ C*(∫ x, |f x*g x| ∂τ) := by
    rw [← integral_const_mul]
    have hi : Integrable (fun x => C*|f x*g x|) τ :=
      (h.2.2.1.integrable ((hf.mul hg).abs)).const_mul C
    apply integral_mono_ae (h.2.2.1.integrable ((hG.mul hw.continuous).abs)) hi
    apply h.2.2.1.2.1.mono
    intro x hx
    have hf₂ : f x ^ 2 = V x := Real.sq_sqrt (hVpos x hx)
    change |G x*w x| ≤ C*|f x*(f x*w x)|
    rw [show f x*(f x*w x) = (f x)^2*w x by ring,hf₂,abs_mul,abs_mul,abs_of_nonneg (hVpos x hx)]
    exact (mul_le_mul_of_nonneg_right (hDom x hx) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hS : (∫ x, |f x*g x| ∂τ) ≤
      Real.sqrt (∫ x, f x^2 ∂τ) * Real.sqrt (∫ x, g x^2 ∂τ) := by
    simp_rw [abs_mul]
    exact integral_abs_mul_le_sqrt_mul_sqrt hfL hgL
  have hInt₁ : (∫ x, f x^2 ∂τ) = ∫ x, V x ∂τ :=
    integral_congr_ae (h.2.2.1.2.1.mono fun x hx => Real.sq_sqrt (hVpos x hx))
  have hInt₂ : (∫ x, g x^2 ∂τ) = ∫ x, w x^2*V x ∂τ :=
    integral_congr_ae (h.2.2.1.2.1.mono fun x hx => by
      change (f x*w x)^2 = _
      rw [mul_pow,show f x^2 = V x from Real.sq_sqrt (hVpos x hx),mul_comm])
  have h₁ : 0 ≤ ∫ x, f x^2 ∂τ := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ x, g x^2 ∂τ := integral_nonneg fun _ => sq_nonneg _
  have hSq := pow_le_pow_left₀ (abs_nonneg _)
    (hAbs.trans (hDom'.trans (mul_le_mul_of_nonneg_left hS hC))) 2
  rw [sq_abs, mul_pow, mul_pow,Real.sq_sqrt h₁,Real.sq_sqrt h₂,hInt₁,hInt₂] at hSq
  have ht := actual_round_weighted_positive_trace hn h.1.continuous hV hw hl hB
    ((round_support n).mono fun x hx => (h.2.2.2 x hx).1.le)
    ((round_support n).mono hVpos) hFirst
  have hm : 0 ≤ C^2*(∫ x, V x ∂τ) := mul_nonneg (sq_nonneg _)
    (integral_nonneg_of_ae (h.2.2.1.2.1.mono hVpos))
  rw [hW]
  rw [← mul_assoc] at hSq
  exact hSq.trans ((mul_le_mul_of_nonneg_left ht hm).trans_eq (by ring))

/-- The gradient of the actual centered Poisson solution for a signed
dominated charge, in the scale-l dual test norm, with numerical constant. -/
theorem round_charge_gradient_dual_of_positive_heat (hn : 2 ≤ n)
    {ρ V G u : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hG : Continuous G) (hu : ContDiff ℝ ∞ u)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ V x)
    {C l B : ℝ} (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1) (hB : 0 ≤ B)
    (hDom : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |G x| ≤ C*V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B)
    (hPoisson : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      -lapS u x = ρ x*G x-(∫ y, G y ∂weighted ρ))
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, ⟪gradS u x,Y x⟫_ℝ ∂round n)^2 ≤
      (3*C^2*(∫ x, V x ∂weighted ρ)*B)/(1-Real.exp (-1)) *
        ∫ x, l⁻¹*‖Y x‖^2 + hsSq (covD Y x) ∂round n := by
  have hn₀ : 0 < n := by omega
  have hV₀ : 0 ≤ ∫ x, V x ∂weighted ρ := integral_nonneg_of_ae (h.2.2.1.2.1.mono hVpos)
  have hDenom : 0 ≤ 1-Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hM : 0 ≤ C^2*(∫ x, V x ∂weighted ρ)*(B/(1-Real.exp (-1))) := by positivity
  have hh := round_poisson_gradient_dual hn hu (h.1.continuous.mul hG) hPoisson hl hl₁ hM
    (fun w hw => round_charge_dual_of_positive_heat hn₀ h hV hG hVpos hC hl hB hDom hFirst hw) hY hTan
  convert hh using 1
  ring

end YauGap.Recovery
