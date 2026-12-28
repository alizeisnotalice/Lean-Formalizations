module
public import R564R566.UniformConditioning
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {Ω I α:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] [Fintype I] [Fintype α]

def weightedPowerAverage (π:I→ℝ) (time:I→ℤ) (V:ProbabilityAction ℤ Ω μ)
    (a:α→ℤ) (f:α→Ω→ℂ) (x:Ω) : ℂ :=
  ∑ i,(π i:ℂ)*powerPoint V a f (time i) x

theorem weightedPower_measurable (π:I→ℝ) (time:I→ℤ) (V:ProbabilityAction ℤ Ω μ)
    (a:α→ℤ) (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) :
    Measurable (weightedPowerAverage π time V a f) := by
  unfold weightedPowerAverage
  exact Finset.measurable_sum _ fun i hi=>(powerPoint_measurable V a f hf _).const_mul _

theorem weightedPower_norm (π:I→ℝ) (hπ:∀i,0 ≤ π i) (hMass:∑i,π i=1) (time:I→ℤ)
    (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (hf:∀i x,‖f i x‖ ≤ 1) (x:Ω) :
    ‖weightedPowerAverage π time V a f x‖ ≤ 1 := by
  unfold weightedPowerAverage
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hπ _)]
  exact (sum_le_sum (fun i hi=>mul_le_of_le_one_right (hπ _) (powerPoint_norm V a f hf _ _))).trans_eq hMass

theorem weightedPower_pair (π:I→ℝ) (time:I→ℤ) (V:ProbabilityAction ℤ Ω μ) {k:ℕ}
    (a:α→ℤ) (d:ℤ) (ha:∀i:Option α,d ≤ withZeroPosition a i ∧ withZeroPosition a i ≤ d+(k:ℤ))
    (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1)
    (g:Ω→ℂ) (hg:Measurable g) (hgB:∀x,‖g x‖ ≤ 1) :
    (∫x,g x*weightedPowerAverage π time V a f x ∂μ) =
      ∑i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) (filledInputs a d k ha f g) (time i) := by
  unfold weightedPowerAverage
  simp_rw [mul_sum]
  have he (x:Ω) (i:I) : g x * ((π i:ℂ)*powerPoint V a f (time i) x) = (π i:ℂ)*(g x*powerPoint V a f (time i) x) := by ring
  simp_rw [he]
  have hI : ∀ i,Integrable (fun x=>(π i:ℂ)*(g x*powerPoint V a f (time i) x)) μ := by
    intro i
    apply Integrable.const_mul
    exact Integrable.of_bound (hg.mul (powerPoint_measurable V a f hf _)).aestronglyMeasurable 1
      (ae_of_all μ (fun x=>by rw [norm_mul]; exact mul_le_one₀ (hgB _) (norm_nonneg _) (powerPoint_norm V a f hb _ _)))
  rw [integral_finsetSum _ (fun i hi=>hI i)]
  apply sum_congr rfl; intro i hi
  rw [integral_const_mul,filled_scalar_correlation V a d k ha f g]

theorem weightedScalar_to_L2 {π σ:I→ℝ} (hπ:∀i,0 ≤ π i) (hσ:∀i,0 ≤ σ i)
    (hπ1:∑i,π i=1) (hσ1:∑i,σ i=1) (time:I→ℤ) (V:ProbabilityAction ℤ Ω μ)
    {k:ℕ} (a:α→ℤ) (d:ℤ) (ha:∀i:Option α,d ≤ withZeroPosition a i ∧ withZeroPosition a i ≤ d+(k:ℤ))
    (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1) (ε:ℝ) (he:0 ≤ ε)
    (hScalar:∀ g:Fin (k+1)→Ω→ℂ,(∀i,Measurable (g i))→(∀i x,‖g i x‖ ≤ 1)→
       ‖(∑i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) g (time i))-
         (∑i,(σ i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) g (time i))‖ ≤ ε) :
    lpNorm (fun x=>weightedPowerAverage π time V a f x-weightedPowerAverage σ time V a f x) 2 μ ≤ Real.sqrt (2*ε) := by
  let D := fun x=>weightedPowerAverage π time V a f x-weightedPowerAverage σ time V a f x
  have hD : Measurable D := (weightedPower_measurable π time V a f hf).sub (weightedPower_measurable σ time V a f hf)
  have hB : ∀x,‖D x‖ ≤ 2 := by
    intro x
    have h₁ := weightedPower_norm π hπ hπ1 time V a f hb x
    have h₂ := weightedPower_norm σ hσ hσ1 time V a f hb x
    exact (norm_sub_le _ _).trans (by linarith)
  let g := phaseTest D
  have hg := phaseTest_measurable D hD
  have hgB := phaseTest_norm D
  have hG := hScalar (filledInputs a d k ha f g)
      (filledInputs_measurable a d k ha f g hf hg) (filledInputs_norm a d k ha f g hb hgB)
  rw [←weightedPower_pair π time V a d ha f hf hb g hg hgB,
    ←weightedPower_pair σ time V a d ha f hf hb g hg hgB] at hG
  have hInt (τ:I→ℝ) (hτ:∀i,0 ≤ τ i) (hτ1:∑i,τ i=1) :
      Integrable (fun x=>g x*weightedPowerAverage τ time V a f x) μ :=
    Integrable.of_bound (hg.mul (weightedPower_measurable τ time V a f hf)).aestronglyMeasurable 1
      (ae_of_all _ (fun x=>by rw [norm_mul]; exact mul_le_one₀ (hgB _) (norm_nonneg _) (weightedPower_norm τ hτ hτ1 time V a f hb x)))
  rw [←integral_sub (hInt π hπ hπ1) (hInt σ hσ hσ1)] at hG
  have hPair : ∀x,g x*weightedPowerAverage π time V a f x -
      g x*weightedPowerAverage σ time V a f x = (‖D x‖:ℂ) := fun x=>by
    rw [←mul_sub]; exact phaseTest_mul D x
  simp_rw [hPair] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun x=>norm_nonneg _)] at hG
  change lpNorm D 2 μ ≤ _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hD.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
  rw [←one_div (2:ℝ),←Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  have hI₁ : Integrable (fun x=>‖D x‖) μ := Integrable.of_bound hD.norm.aestronglyMeasurable 2 (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact hB x))
  have hI₂ : Integrable (fun x=>‖D x‖^2) μ := Integrable.of_bound (hD.norm.pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hB x,norm_nonneg (D x)]))
  have hM := integral_mono_ae hI₂ (hI₁.const_mul (2:ℝ)) (ae_of_all μ (fun x=>show ‖D x‖^2 ≤ 2*‖D x‖ by
    nlinarith [mul_nonneg (norm_nonneg (D x)) (sub_nonneg.mpr (hB x))]))
  rw [integral_const_mul] at hM
  linarith

end PTZ.R564R566
