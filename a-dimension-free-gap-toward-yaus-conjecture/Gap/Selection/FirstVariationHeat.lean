module

public import Gap.Selection.ActualMajorantHeat
public import Gap.Core.Smoothing.Parameters

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {σ : Measure (Amb n)} {A : Amb n → End n} {F : Amb n → Amb n}

theorem finite_round_param (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) :
    Smoothing.CompactParam σ (fun x => x) :=
  ⟨aestronglyMeasurable_id, sphere (0 : Amb n) (Real.sqrt n), isCompact_sphere _ _,
    hσ.mono fun x hx => mem_sphere_zero_iff_norm.mpr hx⟩

theorem firstVariation_stress_param {budget : ℝ} (hσ : HasFirstVariationStress σ A F budget) :
    Smoothing.CompactParam σ (fun x => (x, A x)) := by
  refine ⟨aestronglyMeasurable_id.prodMk hσ.2.2.1,
    sphere (0 : Amb n) (Real.sqrt n) ×ˢ closedBall (0 : End n) 1,
    (isCompact_sphere _ _).prod (isCompact_closedBall _ _), ?_⟩
  filter_upwards [hσ.2.1,hσ.2.2.2.1] with x hx hA
  exact ⟨mem_sphere_zero_iff_norm.mpr hx, by simpa using Smoothing.admissible_norm_le hA⟩

/-- Heat differentiation for any finite round law. The integrable domination
in time uses compact support and requires no stationarity. -/
theorem finite_actual_heat_flow_deriv [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {f : Amb n → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : HasDerivAt (fun r => flow 0 σ f r x) (flow 1 σ f t x) t := by
  let F (a : ℕ) (v : ℝ) (y : Amb n) := series n a 0 v (coord x y) * f y
  let M := ∑' l, majorant n 3 1 (t/2) l
  have hc (a : ℕ) {v : ℝ} (hv : 0 < v) : Continuous (F a v) :=
    ((series_smooth hn a 0 hv).continuous.comp (coord_smooth x).continuous).mul hf
  have hm : ∀ᶠ v in 𝓝 t, AEStronglyMeasurable (F 0 v) σ :=
    (lt_mem_nhds ht).mono fun _ hv => (hc _ hv).aestronglyMeasurable
  have hb : ∀ᵐ y ∂σ, ∀ v ∈ Ioi (t/2), ‖F 1 v y‖ ≤ M * ‖f y‖ := by
    filter_upwards [hσ] with y hy
    intro v hv
    have hr := coord_range hn hx hy
    have hv' := (half_pos ht).trans (mem_Ioi.mp hv)
    simp only [F,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_tsum_le_tsum_norm (summable_term hn 1 0 hv' (coord x y)).norm).trans
    exact (summable_term hn 1 0 hv' (coord x y)).norm.tsum_le_tsum
      (fun l => term_bound hn 1 0 l (mem_Ioi.mp hv).le (by rw [abs_of_nonneg hr.1]; exact hr.2))
      (majorant_summable hn _ _ (half_pos ht))
  have hd : ∀ᵐ y ∂σ, ∀ v ∈ Ioi (t/2), HasDerivAt (fun r => F 0 r y) (F 1 v y) v :=
    ae_of_all _ fun y v hv => (series_deriv_t hn 0 0 ((half_pos ht).trans hv) _).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (half_lt_self ht))
    hm ((finite_round_param hσ).integrable (hc 0 ht)) (hc 1 ht).aestronglyMeasurable hb
    (((finite_round_param hσ).integrable hf.norm).const_mul _) hd).2

theorem finite_actual_heat_density_hasDerivAt [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ y, Heat.kernel n r x y ∂σ) (∫ y, lapS (Heat.kernel n t x) y ∂σ) t := by
  have hd := finite_actual_heat_flow_deriv hn hσ (show Continuous (fun _ : Amb n => (1 : ℝ))
    from continuous_const) ht hx
  have hv : Heat.flow 1 σ (fun _ => 1) t x = ∫ y, lapS (Heat.kernel n t x) y ∂σ := by
    unfold Heat.flow
    apply integral_congr_ae
    filter_upwards [hσ] with y hy
    rw [mul_one]
    exact (Heat.series_deriv_t hn 0 0 ht (Heat.coord x y)).unique (Heat.kernel_heat hn hx hy ht)
  have hp (r : ℝ) : Heat.flow 0 σ (fun _ => 1) r x = ∫ y, Heat.kernel n r x y ∂σ := by
    unfold Heat.flow
    simp only [mul_one]
    rfl
  simp only [hp,hv] at hd
  exact hd

theorem firstVariation_integral_Lop (hn : 0 < n) {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    (∫ x, Lop A f x ∂σ) = ∫ x, ⟪F x,gradS f x⟫_ℝ ∂σ := by
  have hTest := hσ.2.2.2.2.2.2.2 (gradS f) (Geometry.contDiff_gradS hf)
    (fun x hx => proj_tangent hn hx (gradient f x))
  have heq : (fun x => Lop A f x) =ᵐ[σ] fun x => -stressDivTest A (gradS f) x :=
    hσ.2.2.2.1.mono fun x hx => by
      change -(LinearMap.trace ℝ (Amb n) ((A x).comp (covD (gradS f) x)).toLinearMap) = _
      rw [trace_covD_stress hx]
  rw [integral_congr_ae heq, integral_neg, hTest]

/-- The complementary heat score controls density evolution with the signed
first variation source. -/
theorem firstVariation_heat_density_lower (hn : 0 < n) {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, ⟪complement A y (gradS (Heat.kernel n t x) y),gradS (Heat.kernel n t x) y⟫_ℝ /
      Heat.kernel n t x y ∂σ) -
      (∫ y, Heat.kernel n t x y ∂σ) / (2*t) -
      (∫ y, ⟪F y,gradS (Heat.kernel n t x) y⟫_ℝ ∂σ) ≤ ∫ y, lapS (Heat.kernel n t x) y ∂σ := by
  letI := hσ.1
  let k := Heat.kernel n t x
  let score (y : Amb n) := ⟪complement A y (gradS k y),gradS k y⟫_ℝ / k y
  have hk := Heat.kernel_slice hn ht x
  have hL : Integrable (Lop A k) σ := by
    let f (p : Amb n × End n) :=
      -LinearMap.trace ℝ (Amb n) (p.2.comp (hessS k p.1)).toLinearMap
    have hF : Continuous f := by
      change Continuous (fun p : Amb n × End n =>
        -(Moving.traceFiber n (p.2.comp (hessS k p.1))))
      exact ((Moving.traceFiber n).continuous.comp (continuous_snd.clm_comp
        ((Moving.contDiff_roundHess hk).continuous.comp continuous_fst))).neg
    exact (firstVariation_stress_param hσ).integrable hF
  let p := finite_round_param hσ.2.1
  have hD : Integrable (lapS k) σ := p.integrable (Geometry.contDiff_lapS hk).continuous
  have hK : Integrable (fun y => k y / (2*t)) σ := p.integrable (hk.continuous.div_const (2*t))
  have hUpper : Integrable (fun y => lapS k y + Lop A k y + k y/(2*t)) σ := (hD.add hL).add hK
  have hDom : ∀ᵐ y ∂σ, 0 ≤ score y ∧ score y ≤ lapS k y + Lop A k y + k y/(2*t) := by
    filter_upwards [hσ.2.1,hσ.2.2.2.1] with y hy hA
    exact ⟨div_nonneg (Geometry.complement_pos hn hy hA _) (Heat.kernel_positive hn ht hx hy).le,
      Heat.complement_score_le hn ht hx hy hA⟩
  have hMeas : AEStronglyMeasurable score σ := by
    have hP := Geometry.contDiff_proj.continuous.aestronglyMeasurable (μ := σ)
    have hV := (Geometry.contDiff_gradS hk).continuous.aestronglyMeasurable (μ := σ)
    have he : Continuous (fun p : End n × Amb n => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    have hp : AEStronglyMeasurable (fun y => complement A y (gradS k y)) σ :=
      he.comp_aestronglyMeasurable ((hP.sub hσ.2.2.1).prodMk hV)
    change AEStronglyMeasurable (fun y => ⟪complement A y (gradS k y),gradS k y⟫_ℝ / k y) σ
    simp only [div_eq_mul_inv]
    exact (hp.inner hV).mul (measurable_inv.comp hk.continuous.measurable).aestronglyMeasurable
  have hS : Integrable score σ := hUpper.mono' hMeas
    (hDom.mono fun y hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  have hI := integral_mono_ae hS hUpper (hDom.mono fun y hy => hy.2)
  change (∫ y, score y ∂σ) ≤ ∫ y, (lapS k + Lop A k) y + k y/(2*t) ∂σ at hI
  rw [integral_add (hD.add hL) hK] at hI
  change (∫ y, score y ∂σ) ≤ (∫ y, lapS k y + Lop A k y ∂σ) + ∫ y, k y/(2*t) ∂σ at hI
  rw [integral_add hD hL, firstVariation_integral_Lop hn hσ hk, integral_div] at hI
  change (∫ y, score y ∂σ) - (∫ y, k y ∂σ)/(2*t) -
    (∫ y, ⟪F y,gradS k y⟫_ℝ ∂σ) ≤ ∫ y, lapS k y ∂σ
  linarith only [hI]

end YauGap.Selection
