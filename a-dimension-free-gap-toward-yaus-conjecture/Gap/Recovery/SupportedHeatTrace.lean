module

public import Gap.Recovery.DisplacementVariance

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set Metric MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

/-- Integrability on the product of a finite supported law and round volume. -/
theorem supported_heat_prod_integrable
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {F : Amb n × Amb n → ℝ} (hF : Continuous F) :
    Integrable F (μ.prod (round n)) := by
  let S := Metric.sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  have hμ' : ∀ᵐ x ∂μ, x ∈ S :=
    hμ.mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hω : ∀ᵐ x ∂round n, x ∈ S :=
    (round_support n).mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hSup : ∀ᵐ p ∂μ.prod (round n), p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod hS)).mpr
      (hμ'.mono fun x hx => hω.mono fun y hy => show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)
  have hSc : IsCompact S := isCompact_sphere _ _
  have hh := hF.continuousOn.integrableOn_compact (μ := μ.prod (round n)) (hSc.prod hSc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hSup] at hh

/-- Fubini for the transported law of any finite measure on the round sphere. -/
theorem integral_heat_on_supported_eq_density (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) {f : Amb n → ℝ}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    (∫ x, heatApply (kernel n) t f x ∂μ) =
      ∫ y, (∫ x, kernel n t x y ∂μ) * f y ∂round n := by
  have hK := actual_heat_kernel hn
  have hC : Continuous (fun p : Amb n × Amb n => kernel n t p.1 p.2 * f p.2) :=
    (hK.1 t ht).continuous.mul (hf.comp continuous_snd)
  have hPair := supported_heat_prod_integrable hμ hC
  simp only [heatApply, ite_eq_right ht.ne']
  rw [integral_integral_swap hPair]
  simp_rw [integral_mul_const]

theorem integral_heat_on_supported_le (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) {f : Amb n → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ f x)
    {t : ℝ} (ht : 0 < t) {D : ℝ}
    (hD : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → (∫ y, kernel n t y x ∂μ) ≤ D) :
    (∫ x, heatApply (kernel n) t f x ∂μ) ≤ D * ∫ x, f x ∂round n := by
  rw [integral_heat_on_supported_eq_density hn hμ hf ht, ← integral_const_mul]
  have hK := actual_heat_kernel hn
  have hC : Continuous (fun p : Amb n × Amb n => kernel n t p.1 p.2 * f p.2) :=
    (hK.1 t ht).continuous.mul (hf.comp continuous_snd)
  have hPair := supported_heat_prod_integrable hμ hC
  have hi : Integrable (fun y => (∫ x, kernel n t x y ∂μ) * f y) (round n) := by
    simpa only [integral_mul_const] using hPair.integral_prod_right
  exact integral_mono_ae hi ((round_integrable_of_continuous hf).const_mul D)
    ((round_support n).mono fun y hy => mul_le_mul_of_nonneg_right (hD y hy) (hf₀ y hy))

/-- The value of true heat on a compactly supported finite law is a genuine
strong trace, including time zero. -/
def supportedHeatLp (hn : 0 < n) (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) : Lp ℝ 2 μ :=
  if ht : 0 < t then
    (memLp_roundSupport hμ ((heat_solves hn hf).2.1 t ht).continuous).toLp
      (heatApply (kernel n) t f)
  else (memLp_roundSupport hμ hf.continuous).toLp f

theorem supportedHeatLp_ae (hn : 0 < n) (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 ≤ t) :
    supportedHeatLp hn hμ hf t =ᵐ[μ] heatApply (kernel n) t f := by
  unfold supportedHeatLp
  split_ifs with hp
  · exact MemLp.coeFn_toLp _
  · have hz : t = 0 := le_antisymm (le_of_not_gt hp) ht
    subst t
    have hZero : heatApply (kernel n) 0 f = f := by funext x; simp [heatApply]
    rw [hZero]
    exact MemLp.coeFn_toLp _

theorem supportedHeatLp_continuous_at_zero (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContinuousWithinAt (supportedHeatLp hn hμ hf) (Ici 0) 0 := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt (n : ℝ))).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : |f x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM x (mem_sphere_zero_iff_norm.mpr hx)
  have hK := actual_heat_kernel hn
  have hu := heat_solves hn hf
  have hEvent : ∀ᶠ t : ℝ in 𝓝[Ici (0 : ℝ)] 0, t ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
  apply lp_tendsto_of_pointwise_bounded μ _ _ (fun t => heatApply (kernel n) t f) f (2*M)
  · exact hEvent.mono fun t ht => supportedHeatLp_ae hn hμ hf ht
  · have hZero : heatApply (kernel n) 0 f = f := by funext x; simp [heatApply]
    simpa only [hZero] using supportedHeatLp_ae hn hμ hf (t := 0) le_rfl
  · filter_upwards [hEvent] with t ht
    exact hμ.mono fun x hx => by
      calc
        |heatApply (kernel n) t f x - f x| ≤ |heatApply (kernel n) t f x| + |f x| := by
          simpa using abs_sub_le (heatApply (kernel n) t f x) 0 (f x)
        _ ≤ M + M := add_le_add
          (round_heatKernel_apply_abs_le hK hf.continuous M hBound ht hx) (hBound x hx)
        _ = 2*M := by ring
  · apply hμ.mono
    intro x hx
    have hcont := hu.1.comp (continuous_id.continuousOn.prodMk continuousOn_const)
      (show MapsTo (fun t : ℝ => (t,x)) (Ici (0 : ℝ))
        (Ici (0 : ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) from fun t ht => ⟨ht, hx⟩)
    have hh := hcont 0 (mem_Ici.mpr le_rfl)
    change Tendsto (fun t => heatApply (kernel n) t f x) (𝓝[Ici (0 : ℝ)] 0)
      (𝓝 (heatApply (kernel n) 0 f x)) at hh
    have hZero : heatApply (kernel n) 0 f x = f x := by simp [heatApply]
    rwa [hZero] at hh

end YauGap.Recovery
