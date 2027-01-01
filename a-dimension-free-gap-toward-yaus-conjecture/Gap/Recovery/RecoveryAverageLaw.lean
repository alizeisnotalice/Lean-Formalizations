module

public import Gap.Recovery.RecoveryUpperFatou
public import Gap.Recovery.SmallObservedGradient

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory
open scoped ENNReal

/-- The normalized Lebesgue measure used for the recovery fractions. -/
def recoveryAverageLaw (h : ℝ) : Measure ℝ :=
  ENNReal.ofReal h⁻¹ • volume.restrict (Ioc h (2*h))

theorem recoveryAverageLaw_probability {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (recoveryAverageLaw h) := by
  constructor
  rw [recoveryAverageLaw,smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc]
  change ENNReal.ofReal h⁻¹ * ENNReal.ofReal (2*h-h) = 1
  rw [show 2*h-h=h by ring,← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),inv_mul_cancel₀ hh.ne',ENNReal.ofReal_one]

theorem recoveryAverageLaw_real_integral {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    (∫ r, f r ∂recoveryAverageLaw h) = h⁻¹*(∫ r in h..2*h, f r) := by
  rw [recoveryAverageLaw,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le),
    smul_eq_mul,intervalIntegral.integral_of_le (by linarith only [hh.le] : h ≤ 2*h)]

/-- Uniform conversion of an averaged finite-input inequality into the
upper limit used in (M:30). Here (F_d) is the actual bounded nonnegative
scalar tail profile after its weighted lists and log times have been
integrated. The residual constant can depend on the fixed time interval. -/
theorem limsup_recovery_average_of_fixed_tolerance
    {h : ℝ} (hh : 0 < h)
    (P : ℕ → ℝ) (F : ℝ → ℕ → ℝ → ℝ) {B M C d₀ : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C) (hd₀ : 0 < d₀)
    (hMeas : ∀ d ∈ Ioo 0 d₀, ∀ i, Measurable (F d i))
    (hF : ∀ d ∈ Ioo 0 d₀, ∀ i r, r ∈ Ioc h (2*h) → 0 ≤ F d i r ∧ F d i r ≤ M)
    (hLim : ∀ d ∈ Ioo 0 d₀, ∀ r ∈ Ioc h (2*h), limsup (fun i => F d i r) atTop ≤ B)
    (hSplit : ∀ d ∈ Ioo 0 d₀, ∀ i, P i ≤ h⁻¹*(∫ r in h..2*h, F d i r)+C*d) :
    limsup (fun i => ENNReal.ofReal (P i)) atTop ≤ ENNReal.ofReal B := by
  let ν := recoveryAverageLaw h
  let _ : IsProbabilityMeasure ν := recoveryAverageLaw_probability hh
  have hSupport : ∀ᵐ r ∂ν, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  apply limsup_averaged_probability_of_fixed_tolerance ν (fun i => ENNReal.ofReal (P i))
    (fun d i r => ENNReal.ofReal (F d i r)) ENNReal.ofReal_ne_top
    (M := ENNReal.ofReal M) ENNReal.ofReal_ne_top hd₀ hC
  · exact fun d hd i => (hMeas d hd i).ennreal_ofReal
  · exact fun d hd i => hSupport.mono fun r hr => ENNReal.ofReal_le_ofReal (hF d hd i r hr).2
  · intro d hd
    filter_upwards [hSupport] with r hr
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun i => F d i r) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => (hF d hd i r hr).2)
    have hc : IsCoboundedUnder (· ≤ ·) atTop (fun i => F d i r) :=
      IsCoboundedUnder.of_frequently_ge (Frequently.of_forall fun i => (hF d hd i r hr).1)
    rw [← ENNReal.ofReal_limsup hc hb]
    exact ENNReal.ofReal_le_ofReal (hLim d hd r hr)
  · intro d hd i
    have hFi : Integrable (F d i) ν := Integrable.of_bound (hMeas d hd i).aestronglyMeasurable M
      (hSupport.mono fun r hr => by
        have H := hF d hd i r hr
        rw [Real.norm_of_nonneg H.1]
        exact H.2)
    have hF₀ : ∀ᵐ r ∂ν, 0 ≤ F d i r := hSupport.mono fun r hr => (hF d hd i r hr).1
    have hPos := integral_nonneg_of_ae hF₀
    rw [← ofReal_integral_eq_lintegral_ofReal hFi hF₀,← ENNReal.ofReal_add hPos (mul_nonneg hC hd.1.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [recoveryAverageLaw_real_integral hh]
    exact hSplit d hd i

end YauGap.Recovery
