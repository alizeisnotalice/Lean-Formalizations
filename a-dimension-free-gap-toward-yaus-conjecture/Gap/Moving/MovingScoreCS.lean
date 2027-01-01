module

public import Gap.Angular.ActualProjectedScore
public import Gap.Moving.TimeAbsorption

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace Filter
open scoped InnerProductSpace

namespace YauGap.Moving

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Apply Cauchy--Schwarz in the actual averaging measure after the
componentwise projected normal estimate. -/
theorem integral_norm_sq_le_score_product {Z : Ω → H} {a n : Ω → ℝ}
    (hZ : Integrable Z μ) (ha : Integrable a μ) (hn : Integrable n μ)
    (ha₀ : 0 ≤ᵐ[μ] a) (hn₀ : 0 ≤ᵐ[μ] n)
    (h : ∀ᵐ x ∂μ, ‖Z x‖^2 ≤ a x*n x) :
    ‖∫ x, Z x ∂μ‖^2 ≤ (∫ x, a x ∂μ)*(∫ x, n x ∂μ) := by
  let f := fun x => Real.sqrt (a x)
  let g := fun x => Real.sqrt (n x)
  have hf₂ : (fun x => f x^2) =ᵐ[μ] a := ha₀.mono (fun x hx => Real.sq_sqrt hx)
  have hg₂ : (fun x => g x^2) =ᵐ[μ] n := hn₀.mono (fun x hx => Real.sq_sqrt hx)
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable)).2 (ha.congr hf₂.symm)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hn.aestronglyMeasurable)).2 (hn.congr hg₂.symm)
  have hfg : Integrable (fun x => f x*g x) μ := memLp_one_iff_integrable.mp (hf.mul hg)
  have hS : ∀ᵐ x ∂μ, ‖Z x‖ ≤ f x*g x := by
    filter_upwards [h,hf₂,hg₂] with x hx hfa hga
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rwa [mul_pow,hfa,hga]
  have hNorm := (norm_integral_le_integral_norm (μ := μ) Z).trans (integral_mono_ae hZ.norm hfg hS)
  have hCS := YauGap.integral_abs_mul_le_sqrt_mul_sqrt hf hg
  simp only [f,g,abs_of_nonneg (Real.sqrt_nonneg _)] at hCS
  have hOut := pow_le_pow_left₀ (norm_nonneg _) (hNorm.trans hCS) 2
  rwa [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),integral_congr_ae hf₂,integral_congr_ae hg₂] at hOut

/-- Add the controlled remainder using the positive reserve in the
moving derivative. This is the algebraic step in (W:18). -/
theorem moving_score_with_error {R E : H} {a n v : ℝ}
    (ha : 0 ≤ a) (hn : 0 ≤ n) (hv : 0 < v) (hR : ‖R‖^2 ≤ a*n) :
    ‖R+E‖^2 ≤ (a+8*‖E‖^2/v)*(n+v/8) := by
  let b := 8*‖E‖^2/v
  let m := v/8
  have hb : 0 ≤ b := by positivity
  have hm : 0 ≤ m := by positivity
  have hE : ‖E‖^2 = b*m := by dsimp only [b,m]; field_simp [hv.ne']
  have hR' : ‖R‖ ≤ Real.sqrt (a*n) := (Real.le_sqrt (by positivity) (by positivity)).mpr hR
  have hE' : ‖E‖ = Real.sqrt (b*m) := by rw [← hE,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hN := (norm_add_le R E).trans (add_le_add hR' hE'.le)
  have hNN := pow_le_pow_left₀ (norm_nonneg _) hN 2
  rw [show a*n = (Real.sqrt a*Real.sqrt n)^2 by rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hn],
      show b*m = (Real.sqrt b*Real.sqrt m)^2 by rw [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hm],
      Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (show 0 ≤ Real.sqrt a*Real.sqrt n by positivity),
      abs_of_nonneg (show 0 ≤ Real.sqrt b*Real.sqrt m by positivity)] at hNN
  refine hNN.trans ?_
  change (Real.sqrt a*Real.sqrt n+Real.sqrt b*Real.sqrt m)^2 ≤ (a+b)*(n+m)
  nlinarith only [sq_nonneg (Real.sqrt a*Real.sqrt m-Real.sqrt b*Real.sqrt n),
    Real.sq_sqrt ha,Real.sq_sqrt hn,Real.sq_sqrt hb,Real.sq_sqrt hm,
    show (Real.sqrt a*Real.sqrt n)^2=a*n by rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hn],
    show (Real.sqrt a*Real.sqrt m)^2=a*m by rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hm],
    show (Real.sqrt b*Real.sqrt n)^2=b*n by rw [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hn],
    show (Real.sqrt b*Real.sqrt m)^2=b*m by rw [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hm]]

end YauGap.Moving
