module
public import Gap.Moving.LogDoubleAbsolute

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace YauGap.Moving

/-- Convert a finite nonnegative absolute budget of a measurable
representative into a real signed integral bound. -/
theorem signed_log_absolute {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hg : Measurable g) (he : g =ᵐ[μ] f) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ w,ENNReal.ofReal |f w| ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ w,|f w| ∂μ) ≤ C := by
  have hF : AEStronglyMeasurable f μ := hg.aestronglyMeasurable.congr he
  have hi : Integrable f μ := ⟨hF,(hasFiniteIntegral_iff_norm f).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have e : ENNReal.ofReal (∫ w,|f w| ∂μ) = ∫⁻ w,ENNReal.ofReal |f w| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => abs_nonneg _)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp (e.trans_le h)⟩

/-- Integrate the signed angular heat identity and absorb the two
error budgets while keeping the exact signed primitive term. -/
theorem signed_angular_log_budget {μ : Measure ℝ}
    {a b j p q d x y B : ℝ → ℝ} {C₀ C₁ C₂ C₃ C₄ C₅ : ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hj : Integrable j μ)
    (hp : Integrable p μ) (hq : Integrable q μ) (hd : Integrable d μ)
    (hx : Integrable x μ) (hy : Integrable y μ) (hB : Integrable B μ)
    (hId : b =ᵐ[μ] (fun w => j w+(1/2:ℝ)*x w+y w-p w-q w+B w))
    (hCap : (∫ w,a w ∂μ) ≤ (∫ w,b w ∂μ)+C₀)
    (hinit : (∫ w,j w ∂μ) ≤ C₁)
    (hfirst : (∫ w,d w ∂μ) ≤ (∫ w,p w ∂μ)+C₂)
    (hsecond : (∫ w,|q w| ∂μ) ≤ C₃)
    (hW16 : (∫ w,|x w|+|y w| ∂μ) ≤ C₄)
    (hcurvature : (∫ w,|B w| ∂μ) ≤ C₅) :
    (∫ w,a w ∂μ)+(∫ w,d w ∂μ) ≤ C₀+C₁+C₂+C₃+C₄+C₅ := by
  have hx' := hx.const_mul (1/2:ℝ)
  have h₁ : Integrable (fun w => j w+(1/2:ℝ)*x w) μ := hj.add hx'
  have h₂ : Integrable (fun w => j w+(1/2:ℝ)*x w+y w) μ := h₁.add hy
  have h₃ : Integrable (fun w => j w+(1/2:ℝ)*x w+y w-p w) μ := h₂.sub hp
  have h₄ : Integrable (fun w => j w+(1/2:ℝ)*x w+y w-p w-q w) μ := h₃.sub hq
  have hInt := integral_congr_ae hId
  rw [integral_add h₄ hB,integral_sub h₃ hq,integral_sub h₂ hp,integral_add h₁ hy,
    integral_add hj hx',integral_const_mul] at hInt
  have hB₀ : (∫ w,B w ∂μ) ≤ (∫ w,|B w| ∂μ) :=
    integral_mono hB hB.norm (fun _ => le_abs_self _)
  have hq₀ : -(∫ w,q w ∂μ) ≤ ∫ w,|q w| ∂μ := by
    rw [← integral_neg]
    exact integral_mono hq.neg hq.norm (fun _ => neg_le_abs _)
  have hW : (1/2:ℝ)*(∫ w,x w ∂μ)+(∫ w,y w ∂μ) ≤
      ∫ w,|x w|+|y w| ∂μ := by
    rw [← integral_const_mul,← integral_add hx' hy]
    apply integral_mono (hx'.add hy) (hx.norm.add hy.norm) fun w => ?_
    change (1/2:ℝ)*x w+y w ≤ |x w|+|y w|
    have h := mul_le_mul_of_nonneg_left (le_abs_self (x w)) (show (0:ℝ) ≤ 1/2 by norm_num)
    linarith only [h,abs_nonneg (x w),le_abs_self (y w)]
  linarith only [hCap,hinit,hfirst,hsecond,hW16,hcurvature,hInt,hB₀,hq₀,hW]

end YauGap.Moving
