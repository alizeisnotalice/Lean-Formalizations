module

public import Gap.Selection.WeightedHeatSemigroup
public import Gap.Moving.HeatFirstExit

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

variable {n : ℕ}

/-- Probability transition from a point of the physical sphere at a positive time. -/
def roundTransition (n : ℕ) (t : ℝ) (x : Amb n) : Measure (Amb n) :=
  (round n).withDensity (fun y => ENNReal.ofReal (kernel n t x y))

theorem roundTransition_probability (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : IsProbabilityMeasure (roundTransition n t x) := by
  constructor
  rw [roundTransition,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((isotropic_round_stress hn).integrable (kernel_slice hn ht x).continuous)
      ((round_support n).mono (fun y hy => (kernel_positive hn ht hx hy).le)),
    kernel_mass hn ht hx,ENNReal.ofReal_one]

theorem roundTransition_support (n : ℕ) (t : ℝ) (x : Amb n) :
    ∀ᵐ y ∂roundTransition n t x, ‖y‖ = Real.sqrt n :=
  (withDensity_absolutelyContinuous _ _).ae_le (round_support n)

theorem roundTransition_integral_eq_heat (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (f : Amb n → ℝ) :
    (∫ y, f y ∂roundTransition n t x) = heatApply (kernel n) t f x := by
  have hM : Measurable (fun y => ENNReal.ofReal (kernel n t x y)) :=
    ENNReal.measurable_ofReal.comp (kernel_slice hn ht x).continuous.measurable
  rw [roundTransition,integral_withDensity_eq_integral_toReal_smul hM
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f, heatApply,ite_eq_right ht.ne']
  apply integral_congr_ae
  filter_upwards [round_support n] with y hy
  rw [ENNReal.toReal_ofReal (kernel_positive hn ht hx hy).le,smul_eq_mul]

theorem roundTransition_real_apply (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {S : Set (Amb n)} (hS : MeasurableSet S) :
    ((roundTransition n t x) S).toReal = ∫ y in S, kernel n t x y ∂round n := by
  rw [roundTransition,withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal ((isotropic_round_stress hn).integrable (kernel_slice hn ht x).continuous).restrict
      (ae_restrict_of_ae ((round_support n).mono (fun y hy => (kernel_positive hn ht hx hy).le))),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae
      (ae_restrict_of_ae ((round_support n).mono (fun y hy => (kernel_positive hn ht hx hy).le))))]

/-- Scalar heat density of a finite measure supported on the round sphere. -/
def measureHeat {n : ℕ} (σ : Measure (Amb n)) (t : ℝ) (x : Amb n) : ℝ :=
    ∫ y, kernel n t x y ∂σ

theorem measureHeat_semigroup (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, measureHeat σ s y ∂roundTransition n t x) = measureHeat σ (t+s) x := by
  rw [roundTransition_integral_eq_heat hn ht hx]
  have he (r : ℝ) : measureHeat σ r = weightedHeatDensity (kernel n) σ (fun _ => 1) r := by
    funext y
    simp only [measureHeat,weightedHeatDensity,mul_one]
  rw [he s,he (t+s)]
  exact weightedHeatDensity_semigroup hn hσ hs ht continuous_const hx

theorem measureHeat_integrable_transition (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : Integrable (measureHeat σ s) (roundTransition n t x) := by
  let : IsProbabilityMeasure (roundTransition n t x) := roundTransition_probability hn ht hx
  have he : measureHeat σ s = weightedHeatDensity (kernel n) σ (fun _ => 1) s := by
    funext y
    simp only [measureHeat,weightedHeatDensity,mul_one]
  rw [he]
  let K := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hK : ∀ᵐ y ∂roundTransition n t x, y ∈ K := by
    simpa only [K,Metric.mem_sphere,dist_zero_right] using roundTransition_support n t x
  have hg := (weightedHeatDensity_smooth hn hσ hs (contDiff_const (c := (1 : ℝ)))).continuous
  rw [← Measure.restrict_eq_self_of_ae_mem hK]
  exact hg.continuousOn.integrableOn_compact (isCompact_sphere _ _)

/-- The finite first-exit expansion for the actual kernel, with a finite
terminal measure and arbitrary measurable level function. -/
theorem measureHeat_first_exit_finite (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {d h b M P : ℕ → ℝ} {N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ k, 0 < d k) (hh : ∀ k, 0 < h k) (hdt : ∀ k, d k = h k+d (k+1))
    (hM : ∀ k, 0 ≤ M k) (hP : ∀ k, 0 ≤ P k)
    (hF : ∀ k y, ‖y‖ = Real.sqrt n → measureHeat σ (d k) y ≤ M k)
    (hTail : ∀ k x, ‖x‖ = Real.sqrt n →
      (∫ y in {y | b k-b (k+1) < |g y-g x|}, kernel n (h k) x y ∂round n) ≤ P k)
    (hEnd : ∀ x, ‖x‖ = Real.sqrt n → b N ≤ g x → measureHeat σ (d N) x ≤ R)
    (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hb : b 0 ≤ g x) :
    measureHeat σ (d 0) x ≤ (∑ k ∈ Finset.range N, M (k+1)*P k)+R := by
  let S := {y : Amb n | ‖y‖ = Real.sqrt n}
  let μ := fun k x => roundTransition n (h k) x
  let f := fun k x => measureHeat σ (d k) x
  exact heat_first_exit_finite (S := S) hg μ f hR
    (fun k y hy => roundTransition_probability hn (hh k) hy)
    (fun k y _ => roundTransition_support n (h k) y)
    (fun k y hy => measureHeat_integrable_transition hn hσ (hd (k+1)) (hh k) hy)
    (fun k y hy => by
      change measureHeat σ (d k) y = ∫ z, measureHeat σ (d (k+1)) z ∂μ k y
      rw [hdt k,measureHeat_semigroup hn hσ (hd (k+1)) (hh k) hy])
    hM hP hF (fun k y hy => by
      have hB : MeasurableSet {z | b k-b (k+1) < |g z-g y|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (hg.sub (measurable_const (a := g y))))
      rw [show μ k y = roundTransition n (h k) y from rfl,
        roundTransition_real_apply hn (hh k) hy hB]
      exact hTail k y hy)
    hEnd x hx hb

end YauGap.Moving
