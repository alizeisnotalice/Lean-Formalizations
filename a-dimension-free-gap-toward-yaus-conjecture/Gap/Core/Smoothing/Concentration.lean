module
public import Gap.Core.Smoothing.Peak
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Normalized powers of a continuous function with a unique positive peak -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace YauGap.Smoothing

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {w f : X → ℝ} {a : X}

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem separation {ε : ℝ} (he : 0 < ε) (hf : Continuous f) (hw : Continuous w)
    (h0 : ∀ x, 0 ≤ w x) (ha : 0 < w a) (hu : ∀ x, x ≠ a → w x < w a) :
    ∃ r, 0 ≤ r ∧ r < w a ∧ ∀ x, ε ≤ |f x - f a| → w x ≤ r := by
  let K := {x | ε ≤ |f x - f a|}
  have hK : IsClosed K := isClosed_le continuous_const (hf.sub continuous_const).abs
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,hm⟩ := hK.isCompact.exists_isMaxOn hn hw.continuousOn
    have hxa : x ≠ a := by
      rintro rfl
      exact he.not_ge (by simpa [K] using hx)
    exact ⟨w x, h0 x, hu x hxa, fun _ h => hm h⟩
  · exact ⟨0, le_rfl, ha, fun x hx => False.elim (hn ⟨x,hx⟩)⟩

theorem denominator_lower (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) {s : ℝ} (hs : 0 < s) (ha : s < w a) :
    ∃ b : ℝ, 0 < b ∧ ∀ k : ℕ, b * s ^ k ≤ ∫ x, w x ^ k ∂μ := by
  let G := {x | s < w x}
  have ho : IsOpen G := isOpen_lt continuous_const hw
  have hb := ho.measure_pos μ ⟨a,ha⟩
  refine ⟨μ.real G, ENNReal.toReal_pos hb.ne' (measure_ne_top _ _), ?_⟩
  intro k
  have hi : Integrable (fun x => w x ^ k) μ := integrate_compact (hw.pow k)
  calc
    _ = ∫ _ in G, s ^ k ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in G, w x ^ k ∂μ := setIntegral_mono_on (integrable_const _)
      hi.integrableOn ho.measurableSet fun x hx => pow_le_pow_left₀ hs.le (le_of_lt hx) _
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun x => pow_nonneg (h0 x) _)

theorem exponential_remainder {r s b C ε : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * r ^ k < ε * (b * s ^ k) := by
  have hs := hr.trans_lt hrs
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hs.le)
    ((div_lt_one hs).mpr hrs)
  have ht' : Tendsto (fun k : ℕ => C * (r / s) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C
  filter_upwards [ht'.eventually (gt_mem_nhds (mul_pos he hb))] with k hk
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hs k)] at hk
  rwa [← mul_assoc]

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem pointwise_error {r C ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) (h0 : ∀ x, 0 ≤ w x)
    (hC : ∀ x, |f x - f a| ≤ C) (hsep : ∀ x, ε ≤ |f x - f a| → w x ≤ r)
    (k : ℕ) (x : X) :
    |w x ^ k * (f x - f a)| ≤ ε * w x ^ k + C * r ^ k := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg (h0 x) k), mul_comm]
  have hc := (abs_nonneg _).trans (hC x)
  by_cases h : ε ≤ |f x - f a|
  · exact le_add_of_nonneg_of_le (mul_nonneg he.le (pow_nonneg (h0 x) _))
      (mul_le_mul (hC x) (pow_le_pow_left₀ (h0 _) (hsep x h) _) (pow_nonneg (h0 _) _) hc)
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (not_le.mp h).le
      (pow_nonneg (h0 _) _)) (mul_nonneg hc (pow_nonneg hr _))

theorem error_integral (μ : Measure X) [IsProbabilityMeasure μ]
    {r C ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) (hf : Continuous f) (hw : Continuous w)
    (h0 : ∀ x, 0 ≤ w x) (hC : ∀ x, |f x - f a| ≤ C)
    (hsep : ∀ x, ε ≤ |f x - f a| → w x ≤ r) (k : ℕ) :
    |(∫ x, w x ^ k * f x ∂μ) - (∫ x, w x ^ k ∂μ) * f a| ≤
      ε * (∫ x, w x ^ k ∂μ) + C * r ^ k := by
  have hi : Integrable (fun x => w x ^ k) μ := integrate_compact (hw.pow k)
  have hj : Integrable (fun x => w x ^ k * f x) μ := integrate_compact ((hw.pow k).mul hf)
  rw [← integral_mul_const, ← integral_sub hj (hi.mul_const _)]
  simp only [← mul_sub]
  refine abs_integral_le_integral_abs.trans ?_
  have hl : Integrable (fun x => |w x ^ k * (f x - f a)|) μ :=
    integrate_compact (((hw.pow k).mul (hf.sub continuous_const)).abs)
  have hu : Integrable (fun x => ε * w x ^ k + C * r ^ k) μ :=
    (hi.const_mul _).add (integrable_const _)
  refine (integral_mono hl hu (pointwise_error hr he h0 hC hsep k)).trans_eq ?_
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]


/-- Compact-space approximate identity, with no quantitative modulus required. -/
theorem powers_concentrate (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hf : Continuous f) (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x)
    (ha : 0 < w a) (hu : ∀ x, x ≠ a → w x < w a) :
    Tendsto (fun k : ℕ => (∫ x, w x ^ k * f x ∂μ) / (∫ x, w x ^ k ∂μ))
      atTop (𝓝 (f a)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,hr,hrw,hsep⟩ := separation (half_pos he) hf hw h0 ha hu
  obtain ⟨s,hrs,hsa⟩ := exists_between hrw
  have hs := hr.trans_lt hrs
  obtain ⟨b,hb,hb'⟩ := denominator_lower μ hw h0 hs hsa
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf.sub (continuous_const (y := f a))).continuousOn
  have hC' (x : X) : |f x - f a| ≤ C := hC x (mem_univ _)
  filter_upwards [exponential_remainder (C := C) hr hrs hb (half_pos he)] with k hk
  have hi := (mul_pos hb (pow_pos hs k)).trans_le (hb' k)
  rw [Real.dist_eq, div_sub' hi.ne', abs_div, abs_of_pos hi, div_lt_iff₀ hi]
  have hm := hk.trans_le (mul_le_mul_of_nonneg_left (hb' k) (half_pos he).le)
  have hl := error_integral μ hr (half_pos he) hf hw h0 hC' hsep k
  exact hl.trans_lt ((add_lt_add_right hm _).trans_eq (by ring))

theorem peak_concentrates {n : ℕ} {g : Orth n → ℝ} (hg : Continuous g) :
    Tendsto (fun k : ℕ => (∫ U, peak U ^ k * g U ∂H n) / peakMass n k)
      atTop (𝓝 (g 1)) :=
  powers_concentrate (H n) hg (continuous_peak n) peak_nonneg (peak_one_pos n)
    (fun _ h => peak_lt h)

end YauGap.Smoothing
