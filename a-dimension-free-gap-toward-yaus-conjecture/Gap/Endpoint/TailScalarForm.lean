module

public import Gap.Angular.ClippingMajorantBudget
public import Gap.Moving.RoundChain

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A smooth clipped amplitude costs its original three-term form norm
plus the uniform scalar regularization error. -/
theorem smoothFormNorm_scalar_clipping (hn : 0 < n) (h : SmoothPair ρ A)
    {s e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφV : ∀ x, |φ x| ≤ |x|+e)
    (hφD : ∀ x, |deriv φ x| ≤ 1) :
    smoothFormNorm n ρ A s (φ ∘ f) ≤ smoothFormNorm n ρ A s f + e := by
  let τ := weighted ρ
  let _ := h.2.2.1.1
  let g := φ ∘ f
  have hg : ContDiff ℝ ∞ g := hφ.comp hf
  have hD (x : Amb n) : (deriv φ (f x))^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hφD _) 2).trans_eq (by norm_num)
  have hGR : gradS g = fun x => deriv φ (f x) • gradS f x :=
    round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))
  have hGS : gradient g = fun x => deriv φ (f x) • gradient f x :=
    funext (ambient_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp)))
  have hEn : energy τ A g ≤ energy τ A f := by
    have hI {u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) :
        Integrable (fun x => ⟪A x (gradient u x),gradient u x⟫_ℝ) τ :=
      h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient hu).continuous).inner
        (contDiff_gradient hu).continuous)
    unfold energy
    apply integral_mono_ae (hI hg) (hI hf)
    filter_upwards [h.2.2.1.2.2.2.1] with x hx
    change ⟪A x (gradient g x),gradient g x⟫_ℝ ≤ _
    rw [hGS,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two]
    exact mul_le_of_le_one_left (hx.2.2.1 _) (hD x)
  have hGr : roundGradSq n g ≤ roundGradSq n f := by
    have hI {u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) :
        Integrable (fun x => ‖gradS u x‖^2) (round n) :=
      (isotropic_round_stress hn).integrable ((contDiff_gradS hu).continuous.norm.pow 2)
    unfold roundGradSq
    apply integral_mono (hI hg) (hI hf)
    intro x
    change ‖gradS g x‖^2 ≤ _
    rw [hGR,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (hD x)
  have hMf := massSq_nonneg τ f
  have hM : massSq τ g ≤ (Real.sqrt (massSq τ f)+e)^2 := by
    have habs : (∫ x, |f x| ∂τ) ≤ Real.sqrt (massSq τ f) := by
      have hI := stress_integral_mul_abs_le h.2.2.1 hf.continuous.abs
        (continuous_const (y := (1:ℝ)))
      rw [abs_of_nonneg (integral_nonneg fun _ => by positivity)] at hI
      simpa only [massSq,sq_abs,mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] using hI
    have hi₁ : Integrable (fun x => f x^2) τ := h.2.2.1.integrable (hf.continuous.pow 2)
    have hi₂ : Integrable (fun x => 2*e*|f x|) τ := (h.2.2.1.integrable hf.continuous.abs).const_mul (2*e)
    have hi₃ : Integrable (fun _ : Amb n => e^2) τ := integrable_const _
    calc
      _ ≤ ∫ x, f x^2+2*e*|f x|+e^2 ∂τ := by
        apply integral_mono (h.2.2.1.integrable (hg.continuous.pow 2)) ((hi₁.add hi₂).add hi₃)
        intro x
        change (φ (f x))^2 ≤ f x^2+2*e*|f x|+e^2
        have hh := pow_le_pow_left₀ (abs_nonneg (φ (f x))) (hφV (f x)) 2
        nlinarith only [hh,sq_abs (φ (f x)),sq_abs (f x)]
      _ ≤ _ := by
        have hi₁₂ : Integrable (fun x => f x^2+2*e*|f x|) τ := hi₁.add hi₂
        rw [show (∫ x, f x^2+2*e*|f x|+e^2 ∂τ) =
            (∫ x, f x^2+2*e*|f x| ∂τ)+(∫ _ : Amb n, e^2 ∂τ) by
          simpa only [Pi.add_apply] using integral_add hi₁₂ hi₃]
        rw [show (∫ x, f x^2+2*e*|f x| ∂τ) = (∫ x, f x^2 ∂τ)+(∫ x, 2*e*|f x| ∂τ) by
          simpa only [Pi.add_apply] using integral_add hi₁ hi₂]
        rw [integral_const_mul,integral_const,probReal_univ,one_smul]
        change massSq τ f+(2*e)*(∫ x, |f x| ∂τ)+e^2 ≤ _
        nlinarith only [mul_le_mul_of_nonneg_left habs (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he),
          Real.sq_sqrt hMf]
  have hN : Real.sqrt (massSq τ f) ≤ smoothFormNorm n ρ A s f :=
    (smoothFormNorm_bounds h hs f).1
  unfold smoothFormNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hw : 0 ≤ massSq τ f+energy τ A f+s*roundGradSq n f :=
    add_nonneg (add_nonneg hMf (h.2.2.1.energy_nonneg _))
      (mul_nonneg hs (integral_nonneg fun _ => sq_nonneg _))
  have hj := mul_le_mul_of_nonneg_left hN he
  change e*Real.sqrt (massSq τ f) ≤ e*Real.sqrt (massSq τ f+energy τ A f+s*roundGradSq n f) at hj
  nlinarith only [hM,hEn,mul_le_mul_of_nonneg_left hGr hs,Real.sq_sqrt hMf,Real.sq_sqrt hw,hj]

end YauGap.Endpoint
