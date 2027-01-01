module

public import Gap.Angular.ActualSingleCurlTrajectory
public import Gap.Moving.LogBandLength
public import Gap.Geometry.CommonLocalTensorTimeBudget

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- Spatial integration of nonnegative volume loads transfers to any
measurable moving band's time integral through its pointwise occupancy. -/
theorem setIntegral_time_of_band_occupancy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {ν : Measure ℝ} [SFinite ν]
    {B : Set (ℝ × X)} (hBm : MeasurableSet B)
    {L : ℝ} (hL : 0 ≤ L) (hOcc : ∀ᵐ x ∂μ, ν {r | (r,x) ∈ B} ≤ ENNReal.ofReal L)
    {f : X → ℝ} (hfi : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    let F r := ∫ x in {x | (r,x) ∈ B}, f x ∂μ
    Integrable F ν ∧ (∫ r,F r ∂ν) ≤ L*∫ x,f x ∂μ := by
  let F r := ∫ x in {x | (r,x) ∈ B}, f x ∂μ
  let f₀ := hfi.aemeasurable.mk f
  have hf₀m : Measurable f₀ := hfi.aemeasurable.measurable_mk
  have hfAE : f =ᵐ[μ] f₀ := hfi.aemeasurable.ae_eq_mk
  have hfi₀ : Integrable f₀ μ := hfi.congr hfAE
  have hf₁ : 0 ≤ᵐ[μ] f₀ := (hf₀.and hfAE).mono fun x hx ↦ hx.1.trans_eq hx.2
  have hB (r : ℝ) : MeasurableSet {x | (r,x) ∈ B} := hBm.preimage (measurable_const.prodMk measurable_id)
  let P (z : ℝ × X) := B.indicator (f₀ ∘ Prod.snd) z
  have hP : StronglyMeasurable P := ((hf₀m.comp measurable_snd).indicator hBm).stronglyMeasurable
  have hF (r : ℝ) : F r = ∫ x,P (r,x) ∂μ := by
    change (∫ x in {x | (r,x) ∈ B}, f x ∂μ) = _
    rw [integral_congr_ae (ae_restrict_of_ae hfAE),← integral_indicator (hB r)]
    rfl
  have hFm : Measurable F := by
    rw [show F = (fun r ↦ ∫ x,P (r,x) ∂μ) from funext hF]
    exact hP.integral_prod_right'.measurable
  have hFn (r : ℝ) : 0 ≤ F r := integral_nonneg_of_ae (ae_restrict_of_ae hf₀)
  have hFℓ (r : ℝ) : ENNReal.ofReal (F r) =
      ∫⁻ x, B.indicator (fun z : ℝ × X ↦ ENNReal.ofReal (f₀ z.2)) (r,x) ∂μ := by
    change ENNReal.ofReal (∫ x in {x | (r,x) ∈ B},f x ∂μ) = _
    rw [integral_congr_ae (ae_restrict_of_ae hfAE),ofReal_integral_eq_lintegral_ofReal hfi₀.integrableOn
      (ae_restrict_of_ae hf₁),← lintegral_indicator (hB r)]
    rfl
  let Q (z : ℝ × X) := B.indicator (fun p : ℝ × X ↦ ENNReal.ofReal (f₀ p.2)) z
  have hQ : Measurable Q := ((ENNReal.measurable_ofReal.comp hf₀m).comp measurable_snd).indicator hBm
  have hFbound : (∫⁻ r,ENNReal.ofReal (F r) ∂ν) ≤ ENNReal.ofReal L*∫⁻ x,ENNReal.ofReal (f₀ x) ∂μ := by
    simp_rw [hFℓ]
    rw [lintegral_lintegral_swap hQ.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hOcc] with x hx
    have hBx : MeasurableSet {r | (r,x) ∈ B} := hBm.preimage (measurable_id.prodMk measurable_const)
    change (∫⁻ r,{r | (r,x) ∈ B}.indicator (fun _ ↦ ENNReal.ofReal (f₀ x)) r ∂ν) ≤ _
    rw [lintegral_indicator hBx,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
    exact mul_le_mul_left hx _
  have hE : (∫⁻ r,ENNReal.ofReal (F r) ∂ν) ≤ ENNReal.ofReal (L*∫ x,f x ∂μ) := by
    refine hFbound.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hfi₀ hf₁,← ENNReal.ofReal_mul hL,integral_congr_ae hfAE]
  have hFin : Integrable F ν :=
    ⟨hFm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hFn)).mpr
      (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hFin,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFin (ae_of_all _ hFn)] at hE
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (integral_nonneg_of_ae hf₀))).mp hE

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The original single moving band's exact log-time occupancy controls
every integrable nonnegative physical volume density, including the
corrected Hessian and first-order costs of W13. -/
theorem actual_single_band_log_volume_integral (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
    {T c C : ℝ} (hTU : 2*T ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let ν := volume.restrict {r | Real.exp r ≤ T}
    let F r := ∫ x in centralBand c C s v (Real.exp r),f x ∂μ
    Integrable F ν ∧ (∫ r,F r ∂ν) ≤ commonBandLength c C * ∫ x,f x ∂μ := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let ν := volume.restrict {r | Real.exp r ≤ T}
  let B := {z : ℝ × Amb n | Real.exp z.1 ≤ T ∧ c*s ≤ v (Real.exp z.1) z.2 ∧ v (Real.exp z.1) z.2 ≤ C*s}
  let v₀ (z : ℝ × Amb n) := if Real.exp z.1 ∈ Ioo 0 (ε^2/32) then v (Real.exp z.1) z.2 else 0
  have hv₀ : Measurable v₀ := (actual_single_scale_strip_borel hn p h (b := b) hs hε hM u q hq hu).comp
    ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hvEq (r : ℝ) (hr : Real.exp r ≤ T) (x : Amb n) : v₀ (r,x) = v (Real.exp r) x := by
    have hp := Real.exp_pos r
    have hcond : Real.exp r ∈ Ioo 0 (ε^2/32) := ⟨hp,by linarith only [hp,hr,hTU]⟩
    exact ite_eq_left hcond
  have hB : MeasurableSet B := by
    have hSet : B =
        {z : ℝ × Amb n | Real.exp z.1 ≤ T ∧ c*s ≤ v₀ z ∧ v₀ z ≤ C*s} := by
      ext z
      rcases z with ⟨r,x⟩
      by_cases hr : Real.exp r ≤ T
      · change (Real.exp r ≤ T ∧ _) ↔ (Real.exp r ≤ T ∧ _)
        rw [hvEq r hr x]
      · simp [B,hr]
    rw [hSet]
    exact (measurableSet_le (Real.measurable_exp.comp measurable_fst) measurable_const).inter
      ((measurableSet_le measurable_const hv₀).inter (measurableSet_le hv₀ measurable_const))
  have hOcc : ∀ᵐ x ∂μ, ν {r | (r,x) ∈ B} ≤ ENNReal.ofReal (commonBandLength c C) := by
    filter_upwards [hμ] with x hx
    refine (Measure.restrict_le_self _).trans ?_
    exact actual_log_band_length hn p h hs hε hb hM u q hq hq₀ hu hc hcC hTU hx
  obtain ⟨hI,hBound⟩ := setIntegral_time_of_band_occupancy (μ := μ) (ν := ν) hB
    (commonBandLength_nonneg hc hcC) hOcc hf hf₀
  have hEq : (fun r ↦ ∫ x in centralBand c C s v (Real.exp r),f x ∂μ) =ᵐ[ν]
      (fun r ↦ ∫ x in {x | (r,x) ∈ B},f x ∂μ) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_le Real.measurable_exp measurable_const :
      MeasurableSet {r | Real.exp r ≤ T})] with r hr
    have hs : {x | (r,x) ∈ B} = centralBand c C s v (Real.exp r) := by
      ext x
      change (Real.exp r ≤ T ∧ _) ↔ _
      exact and_iff_right hr
    rw [hs]
  exact ⟨hI.congr hEq.symm,(integral_congr_ae hEq).le.trans hBound⟩

end YauGap.Geometry
