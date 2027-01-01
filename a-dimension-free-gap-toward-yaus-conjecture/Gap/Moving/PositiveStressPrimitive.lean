module

public import Gap.Moving.StressHeatPrimitive
public import Gap.Moving.ActualPrimitivePairBudget

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The positive primitive over all heat times with the exact physical
moving weight. -/
def positiveStressPrimitive (μ : Measure (Amb n)) (t : ℝ) (x : Amb n) : ℝ≥0∞ :=
  ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (timeKernel t l)*
    (∫⁻ y, positiveKernel n (l,x,y) ∂μ)

theorem positiveStressPrimitive_measurable (hn : 0 < n) (μ : Measure (Amb n))
    [IsFiniteMeasure μ] (t : ℝ) : Measurable (positiveStressPrimitive μ t) := by
  have hF : Measurable (fun l => ENNReal.ofReal (timeKernel t l)) := by unfold timeKernel; fun_prop
  have hK : Measurable (fun r : (Amb n × ℝ) × Amb n => positiveKernel n (r.1.2,r.1.1,r.2)) :=
    (positiveKernel_measurable hn).comp (by fun_prop)
  have hh : Measurable (fun r : Amb n × ℝ => ENNReal.ofReal (timeKernel t r.2)*
      (∫⁻ y, positiveKernel n (r.2,r.1,y) ∂μ)) :=
    (hF.comp measurable_snd).mul hK.lintegral_prod_right'
  exact hh.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))

/-- A real finite moving heat primitive is dominated by the exact positive
primitive of any larger finite physical spherical source. -/
theorem stressHeatPrimitive_le_positive (hn : 0 < n) (pair : SmoothPair ρ A)
    {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ))
    {σ : Measure (Amb n)} [IsFiniteMeasure σ] (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n)
    (hDom : (weighted ρ).withDensity (fun y => ENNReal.ofReal (f y)) ≤ σ)
    (t L : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ENNReal.ofReal |stressHeatPrimitive (weighted ρ) f t L x| ≤ positiveStressPrimitive σ t x := by
  let τ := weighted ρ
  let μ := τ.withDensity fun y => ENNReal.ofReal (f y)
  let J := Ioo 0 L
  let H := fun l => stressHeatApply τ (f : Amb n → ℝ) l
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le σ hDom
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := (ae_mono hDom) hσ
  have he (l : ℝ) : measureHeat μ l = H l := funext fun y =>
    measureHeat_withDensity_real (Lp.aestronglyMeasurable f).aemeasurable hf l y
  have hJ : ENNReal.ofReal |stressHeatPrimitive τ f t L x| ≤
      ∫⁻ l in J, ENNReal.ofReal ‖timeKernel t l*H l x‖ := by
    unfold stressHeatPrimitive
    rw [← Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans ENNReal.ofReal_toReal_le
  refine hJ.trans ((lintegral_mono_ae ?_).trans (lintegral_mono_set Ioo_subset_Ioi_self))
  filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
  have h : 0 ≤ timeKernel t l := by unfold timeKernel; positivity
  have hH : 0 ≤ H l x := stressHeatApply_nonneg hn hl.1 hx pair.2.2.1.2.1 hf
  rw [Real.norm_of_nonneg (mul_nonneg h hH),ENNReal.ofReal_mul h,← he,← lintegral_positiveKernel_eq hn hμ hl.1 hx]
  exact mul_le_mul_right (lintegral_mono' hDom le_rfl) _

/-- The part of the cutoff pairing containing the total-variation measure
of the weak stress Laplacian spends precisely the scalar (W:9) budget. -/
theorem stressHeatPrimitive_test_dominated (hn : 0 < n) (pair : SmoothPair ρ A)
    {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ))
    {σ : Measure (Amb n)} [IsFiniteMeasure σ] (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n)
    (hDom : (weighted ρ).withDensity (fun y => ENNReal.ofReal (f y)) ≤ σ)
    (t L : ℝ) {χ F : Amb n → ℝ} (hχ : ∀ᵐ y ∂weighted ρ, |χ y| ≤ 1)
    (hF : AEStronglyMeasurable F (weighted ρ)) :
    ENNReal.ofReal |∫ y, F y*(χ y*stressHeatPrimitive (weighted ρ) f t L y) ∂weighted ρ| ≤
      ∫⁻ y, positiveStressPrimitive σ t y ∂(weighted ρ).withDensity (fun x => ENNReal.ofReal |F x|) := by
  let τ := weighted ρ
  let I := fun y => F y*(χ y*stressHeatPrimitive τ f t L y)
  change ENNReal.ofReal |∫ y, I y ∂τ| ≤ _
  rw [← Real.norm_eq_abs]
  refine ((ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm I)).trans ENNReal.ofReal_toReal_le).trans ?_
  have hAbs : AEMeasurable (fun y => ENNReal.ofReal |F y|) τ := by
    change AEMeasurable (ENNReal.ofReal ∘ fun y => |F y|) (weighted ρ)
    simpa only [Real.norm_eq_abs] using
      ENNReal.measurable_ofReal.comp_aemeasurable hF.norm.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀' hAbs
    (positiveStressPrimitive_measurable hn σ t).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [pair.2.2.1.2.1,hχ] with y hy hχy
  have hh := stressHeatPrimitive_le_positive hn pair hf hσ hDom t L hy
  change ENNReal.ofReal ‖F y*(χ y*stressHeatPrimitive τ f t L y)‖ ≤
    ENNReal.ofReal (|F y|)*positiveStressPrimitive σ t y
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg (F y))]
  apply mul_le_mul_right
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) hχy)).trans hh

end YauGap.Moving
