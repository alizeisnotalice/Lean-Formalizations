module

public import Gap.Moving.HighSourceMoment
public import Gap.Moving.CompactHeatMoment
public import Gap.Moving.AuxiliaryBandHeat
public import Gap.Moving.ActualBandJointMeasure
public import Gap.Moving.MeasureHeatVariance

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

/-- Joint Borel positive heat of an arbitrary finite physical source. -/
def positiveHeatSource {n : ℕ} (μ : Measure (Amb n)) (l : ℝ) (x : Amb n) : ℝ≥0∞ :=
  ∫⁻ y, positiveKernel n (l,x,y) ∂μ

theorem positiveHeatSource_measurable {n : ℕ} (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ] :
    Measurable (fun z : ℝ × Amb n => positiveHeatSource μ z.1 z.2) :=
  ((positiveKernel_measurable hn).comp
    (show Measurable (fun z : (ℝ × Amb n) × Amb n => (z.1.1,z.1.2,z.2)) by fun_prop)).lintegral_prod_right'

theorem positiveHeatSource_of_density {n : ℕ} {τ : Measure (Amb n)} {f : Amb n → ℝ}
    (hn : 0 < n) (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) (hi : Integrable f τ) (h₀ : 0 ≤ᵐ[τ] f)
    {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    positiveHeatSource (τ.withDensity (fun y => ENNReal.ofReal (f y))) l x =
      ENNReal.ofReal (stressHeatApply τ f l x) := by
  let μ := τ.withDensity (fun y => ENNReal.ofReal (f y))
  let : IsFiniteMeasure μ := ⟨by
    change (τ.withDensity (fun y => ENNReal.ofReal (f y))) univ < _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi h₀]
    exact ENNReal.ofReal_lt_top⟩
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le hτ
  change positiveHeatSource μ l x = _
  rw [positiveHeatSource,lintegral_positiveKernel_eq hn hμ hl hx,measureHeat_withDensity_real
    hi.aestronglyMeasurable.aemeasurable h₀]

theorem positiveHeatSource_inner_exchange {n : ℕ} (hn : 0 < n)
    {ν σ : Measure (Amb n)} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 < l) :
    (∫⁻ x, positiveHeatSource ν l x ∂σ) = ENNReal.ofReal (∫ x, measureHeat ν l x ∂σ) := by
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hS : ∀ᵐ x ∂σ, x ∈ S := hσ.mono (fun x hx =>
    by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx)
  have hc := (measureHeat_smooth hn hν hl).continuous
  have hi : Integrable (measureHeat ν l) σ := by
    have h := hc.continuousOn.integrableOn_compact (μ := σ) (isCompact_sphere (0:Amb n) (Real.sqrt n))
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hS] at h
  have hPos : 0 ≤ᵐ[σ] measureHeat ν l := hσ.mono fun x hx =>
    integral_nonneg_of_ae (hν.mono fun y hy => (Heat.kernel_positive hn hl hx hy).le)
  rw [ofReal_integral_eq_lintegral_ofReal hi hPos]
  exact lintegral_congr_ae (hσ.mono fun x hx => lintegral_positiveKernel_eq hn hν hl hx)

/-- Use the exact positive time kernel to exchange both early high
source moments and all its spatial restrictions. -/
theorem positiveHeatSource_time_inner_exchange {n : ℕ} (hn : 0 < n)
    {ν σ : Measure (Amb n)} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n)
    {t L a : ℝ} (ht : 0 < t) :
    (∫⁻ x, (∫⁻ l in Ioo (0:ℝ) L, ENNReal.ofReal (timeKernel t l*l^a/l)*
      positiveHeatSource ν l x) ∂σ) =
        ∫⁻ l in Ioo (0:ℝ) L, ENNReal.ofReal ((timeKernel t l*l^a/l)*(∫ x, measureHeat ν l x ∂σ)) := by
  let I := Ioo (0:ℝ) L
  let k := fun l => ENNReal.ofReal (timeKernel t l*l^a/l)
  let C := fun r : ℝ × Amb n => k r.1*positiveHeatSource ν r.1 r.2
  have hk : Measurable k := by unfold k timeKernel; fun_prop
  have hC : Measurable C := (hk.comp measurable_fst).mul (positiveHeatSource_measurable hn ν)
  have hS : Measurable (fun r : Amb n × ℝ => C (r.2,r.1)) := hC.comp measurable_swap
  change (∫⁻ x, (∫⁻ l in I, C (l,x)) ∂σ) = _
  rw [lintegral_lintegral_swap (f := fun x l => C (l,x)) hS.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioo] with l hl
  have hP : Measurable (positiveHeatSource ν l) :=
    (positiveHeatSource_measurable hn ν).comp (measurable_const.prodMk measurable_id)
  have hK : 0 ≤ timeKernel t l*l^a/l := by
    have hl₀ : 0 < l := hl.1
    unfold timeKernel
    positivity
  change (∫⁻ x, k l*positiveHeatSource ν l x ∂σ) = _
  rw [lintegral_const_mul _ hP,positiveHeatSource_inner_exchange hn hν hσ hl.1]
  exact (ENNReal.ofReal_mul hK).symm

end YauGap.Moving
