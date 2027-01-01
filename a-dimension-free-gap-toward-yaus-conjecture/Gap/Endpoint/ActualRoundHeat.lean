module

public import Gap.Core.Heat
public import Gap.Endpoint.HeatDisplacement
public import Gap.Endpoint.ResidualHeatBound

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Selection Heat
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- The actual kernel is globally Borel as a sum of continuous zonal terms. -/
theorem measurable_round_kernel (n : ℕ) :
    Measurable (fun p : ℝ × (Amb n × Amb n) => Heat.kernel n p.1 p.2.1 p.2.2) := by
  unfold Heat.kernel profile series
  exact Measurable.tsum fun l =>
    (term_continuous n 0 0 l).measurable.comp
      (measurable_fst.prodMk ((coord_pair_smooth n).continuous.measurable.comp measurable_snd))

theorem measurable_round_kernel_lintegral (n : ℕ) (r : ℝ) :
    Measurable (fun p : ℝ × (Amb n × Amb n) =>
      ENNReal.ofReal (Heat.kernel n (r * p.1) p.2.2 p.2.1)) :=
  (measurable_round_kernel n).ennreal_ofReal.comp
    ((measurable_const.mul measurable_fst).prodMk
      (measurable_snd.snd.prodMk measurable_snd.fst))

/-- The scalar law in (10.9) and (M:28) with the round probability area
and the actual spherical heat kernel in radius-√n coordinates. -/
def roundHeatDisplacementLaw {ι : Type*}
    (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (τ : Measure (Amb n)) (u : ι → ℝ → Amb n → ℝ≥0∞)
    (f : ι → Amb n → ℝ) (r : ℝ) : Measure ℝ :=
  heatDisplacementLaw indices weight T (round n) τ
    (fun t x y => ENNReal.ofReal (Heat.kernel n t x y)) u f r

/-- No auxiliary Markov law is needed for the uniform total mass used in
the frequency average. The equality is exact for every positive heat fraction. -/
theorem roundHeatDisplacementLaw_univ {ι : Type*} (hn : 0 < n)
    (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (τ : Measure (Amb n)) [SFinite τ] (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n)
    (u : ι → ℝ → Amb n → ℝ≥0∞) (f : ι → Amb n → ℝ)
    {r : ℝ} (hr : 0 < r)
    (hu : ∀ i, Measurable (fun p : ℝ × (Amb n × Amb n) => u i p.1 p.2.1))
    (hf : ∀ i, Measurable (f i)) :
    roundHeatDisplacementLaw indices weight T τ u f r univ =
      ∑ i ∈ indices, weight i * ∫⁻ t, ∫⁻ y, (u i t y) ^ 2 ∂τ ∂logTime T := by
  apply heatDisplacementLaw_univ_of_ae indices weight T (round n) τ _ u f r
    (measurable_round_kernel_lintegral n r) hu hf
  have htime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [htime] with t ht
  filter_upwards [hτ] with y hy
  have hp : 0 < r * t := mul_pos hr ht.1
  simp_rw [kernel_symm (r*t) _ y]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((isotropic_round_stress hn).integrable (kernel_slice hn hp y).continuous)
    ((round_support n).mono fun _ hx => (kernel_positive hn hp hy hx).le),
    kernel_mass hn hp hy, ENNReal.ofReal_one]

/-- Green's identity in the second kernel variable commutes the round
Laplacian through the heat operator on a smooth initial function. -/
theorem round_heat_laplacian_commute (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    lapS (heatApply (Heat.kernel n) t f) x = heatApply (Heat.kernel n) t (lapS f) x := by
  rw [flow_lap hn ht hf.continuous hx, heatApply, ite_eq_right ht.ne', flow]
  have hK := kernel_slice hn ht x
  have hL : (∫ y, series n 1 0 t (coord x y) * f y ∂round n) =
      ∫ y, f y * lapS (Heat.kernel n t x) y ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with y hy
    rw [show lapS (Heat.kernel n t x) y = series n 1 0 t (coord x y) from
      (kernel_heat hn hx hy ht).unique (series_deriv_t hn 0 0 ht _), mul_comm]
  rw [hL]
  have hfirst := round_green hn hK hf
  have hsecond := round_green hn hf hK
  have heq := integral_congr_ae (ae_of_all (round n) fun y =>
    real_inner_comm (gradS (Heat.kernel n t x) y) (gradS f y))
  linarith only [hfirst, hsecond, heq]

/-- The finite positive heat primitive on an ambient continuous test. -/
def roundHeatPrimitive (n : ℕ) (t : ℝ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ r in 0..t, heatApply (Heat.kernel n) r f x

/-- The fundamental theorem of calculus with the constructed spherical
kernel, including the endpoint (r=0). This is the absorption identity
for the smooth residual squares in (P:19). -/
theorem round_heat_primitive_lapS (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundHeatPrimitive n t (lapS f) x = heatApply (Heat.kernel n) t f x - f x := by
  have hcont {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
      ContinuousOn (fun r => heatApply (Heat.kernel n) r g x) (Icc 0 t) :=
    (heat_continuous hn hg).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr.1, hx⟩)
  unfold roundHeatPrimitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hcont hf) ?_ ?_]
  · simp [heatApply]
  · intro r hr
    rw [← round_heat_laplacian_commute hn hr.1 hf hx]
    exact (heat_solves hn hf).2.2.2 r hr.1 x hx
  · exact (hcont (contDiff_lapS hf)).intervalIntegrable_of_Icc ht

theorem intervalIntegrable_round_heat_apply (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hf : Continuous f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    IntervalIntegrable (fun r => heatApply (Heat.kernel n) r f x) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hcont : ContinuousOn (fun r => heatApply (Heat.kernel n) r f x) (Ioc 0 t) := by
    intro r hr
    apply ContinuousAt.continuousWithinAt
    have hp := (flow_continuousAt hn 0 hr.1 hf x).comp (f := fun s : ℝ => (s, x))
      (continuous_id.prodMk (continuous_const (y := x))).continuousAt
    apply hp.congr
    filter_upwards [lt_mem_nhds hr.1] with s hs
    exact congrFun (heatApply_eq hs f).symm x
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const B).mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  apply Recovery.round_heatKernel_apply_abs_le (actual_heat_kernel hn) hf B _ hr.1.le hx
  intro y hy
  exact hB y (by simpa [Metric.mem_sphere] using hy)

theorem round_heat_apply_mono (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y, ‖y‖ = Real.sqrt n → f y ≤ g y) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (Heat.kernel n) t f x ≤ heatApply (Heat.kernel n) t g x := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    simpa [heatApply] using hfg x hx
  simp only [heatApply, ite_eq_right ht.ne']
  have hK := (kernel_slice hn ht x).continuous
  refine integral_mono_ae ((isotropic_round_stress hn).integrable (hK.mul hf))
    ((isotropic_round_stress hn).integrable (hK.mul hg)) ?_
  filter_upwards [round_support n] with y hy
  exact mul_le_mul_of_nonneg_left (hfg y hy) (kernel_positive hn ht hx hy).le

theorem round_heat_apply_const (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (c : ℝ) :
    heatApply (Heat.kernel n) t (fun _ => c) x = c := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    simp [heatApply]
  rw [heatApply, ite_eq_right ht.ne', integral_mul_const, kernel_mass hn ht hx, one_mul]

theorem round_heat_primitive_mono (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y, ‖y‖ = Real.sqrt n → f y ≤ g y) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundHeatPrimitive n t f x ≤ roundHeatPrimitive n t g x :=
  intervalIntegral.integral_mono_on ht (intervalIntegrable_round_heat_apply hn ht hf hx)
    (intervalIntegrable_round_heat_apply hn ht hg hx)
    (fun _ hr => round_heat_apply_mono hn hr.1 hf hg hfg hx)

theorem round_heat_primitive_nonneg (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hF : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ f y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ roundHeatPrimitive n t f x := by
  unfold roundHeatPrimitive
  exact intervalIntegral.integral_nonneg ht
    (fun r hr => Recovery.round_heatKernel_apply_nonneg (actual_heat_kernel hn) hF hr.1 hx)

theorem round_heat_primitive_add (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundHeatPrimitive n t (f + g) x = roundHeatPrimitive n t f x + roundHeatPrimitive n t g x := by
  simp only [roundHeatPrimitive]
  rw [← intervalIntegral.integral_add (intervalIntegrable_round_heat_apply hn ht hf hx)
    (intervalIntegrable_round_heat_apply hn ht hg hx)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  have hr₀ : 0 ≤ r := hr.1
  rcases hr₀.eq_or_lt with he | hr₀
  · subst r
    simp [heatApply]
  simp only [heatApply, ite_eq_right hr₀.ne', Pi.add_apply, mul_add]
  exact integral_add ((isotropic_round_stress hn).integrable ((kernel_slice hn hr₀ x).continuous.mul hf))
    ((isotropic_round_stress hn).integrable ((kernel_slice hn hr₀ x).continuous.mul hg))

theorem round_heat_primitive_smul {t : ℝ} (f : Amb n → ℝ) (x : Amb n) (c : ℝ) :
    roundHeatPrimitive n t (c • f) x = c * roundHeatPrimitive n t f x := by
  simp only [roundHeatPrimitive, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  by_cases hr : r = 0
  · simp [heatApply, hr, Pi.smul_apply, smul_eq_mul]
  simp only [heatApply, ite_eq_right hr, Pi.smul_apply, smul_eq_mul, mul_left_comm (Heat.kernel n r x _)]
  rw [integral_const_mul]

theorem round_heat_primitive_congr (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y, ‖y‖ = Real.sqrt n → f y = g y) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundHeatPrimitive n t f x = roundHeatPrimitive n t g x :=
  le_antisymm (round_heat_primitive_mono hn ht hf hg (fun y hy => (hfg y hy).le) hx)
    (round_heat_primitive_mono hn ht hg hf (fun y hy => (hfg y hy).ge) hx)

end YauGap.Endpoint
