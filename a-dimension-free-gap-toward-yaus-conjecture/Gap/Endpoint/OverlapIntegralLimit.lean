module

public import Gap.Endpoint.TimeFubiniPairing

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Selection
open scoped ENNReal Topology InnerProductSpace

variable {Ω T V : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- The uniform overlap gives absolute time integrability at almost
every physical point even if the full logarithmic measure is infinite. -/
theorem overlap_integral_ae_integrable (μ : Measure Ω) (ν : Measure T)
    [SFinite μ] [SFinite ν] {F : Ω × T → V} (hF : MemLp F 2 (μ.prod ν))
    (S : Set (Ω × T)) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂μ.prod ν, z ∉ S → F z=0) :
    ∀ᵐ x ∂μ, Integrable (fun t => F (x,t)) ν := by
  have hSl := (hF.integrable_norm_pow (p := 2) (by norm_num)).prod_right_ae
  filter_upwards [hSl,hF.aestronglyMeasurable.prodMk_left,hO,Measure.ae_ae_of_ae_prod hSupp]
    with x hSq hm hx hs
  let D := {t : T | (x,t) ∈ S}
  have hD : MeasurableSet D := hS.preimage (measurable_const.prodMk measurable_id)
  let : IsFiniteMeasure (ν.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hx.trans_lt ENNReal.ofReal_lt_top⟩
  have hp : MemLp (fun t => F (x,t)) 2 ν := (memLp_two_iff_integrable_sq_norm hm).mpr hSq
  have hi := (hp.mono_measure (Measure.restrict_le_self (s := D))).integrable (by norm_num)
  apply (integrable_indicator_iff hD).mpr hi |>.congr
  filter_upwards [hs] with t ht
  by_cases htD : t ∈ D
  · rw [Set.indicator_of_mem htD]
  · rw [Set.indicator_of_notMem htD,ht htD]

omit [CompleteSpace V] in
/-- Physical L² convergence of true time integrals over increasing
finite restrictions, controlled by the original product energy on
the shrinking complementary time intervals. -/
theorem overlap_integral_lp_tendsto (μ : Measure Ω) (ν : Measure T)
    [SFinite μ] [SigmaFinite ν] {F : Ω × T → V} (hF : MemLp F 2 (μ.prod ν))
    (S : Set (Ω × T)) (hS : MeasurableSet S) {L : ℝ} (hL : 0 ≤ L)
    (hO : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂μ.prod ν, z ∉ S → F z=0)
    (hW : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 μ)
    (hWj : ∀ j, MemLp (fun x => ∫ t in spanningSets ν j,F (x,t) ∂ν) 2 μ) :
    Tendsto (fun j => (hWj j).toLp _) atTop (𝓝 (hW.toLp _)) := by
  let D j := (spanningSets ν j)ᶜ
  let Q j := (univ : Set Ω) ×ˢ D j
  have hD j : MeasurableSet (D j) := (measurableSet_spanningSets ν j).compl
  have hQ j : MeasurableSet (Q j) := MeasurableSet.univ.prod (hD j)
  let νj j := ν.restrict (D j)
  have hLE j : νj j ≤ ν := Measure.restrict_le_self
  have hp j : (μ.prod (νj j)) ≤ μ.prod ν := Measure.prod_mono le_rfl (hLE j)
  have hTail j := overlap_integral_memLp μ (νj j) F (hF.mono_measure (hp j))
    S hS hL (hO.mono fun x hx => (hLE j _).trans hx) (hSupp.filter_mono (ae_mono (hp j)))
  have hDiff (j : ℕ) :
      (hW.toLp _ - (hWj j).toLp _ : Lp V 2 μ) =ᵐ[μ] fun x => ∫ t,F (x,t) ∂νj j := by
    filter_upwards [Lp.coeFn_sub (hW.toLp _) ((hWj j).toLp _),hW.coeFn_toLp,
      (hWj j).coeFn_toLp,overlap_integral_ae_integrable μ ν hF S hS hO hSupp]
        with x hd hx hy hi
    rw [hd,Pi.sub_apply,hx,hy]
    exact sub_eq_iff_eq_add.mpr ((integral_add_compl (measurableSet_spanningSets ν j) hi).symm.trans (add_comm _ _))
  have hLim : Tendsto (fun j => L*(∫ z,‖F z‖^2 ∂μ.prod (νj j))) atTop (𝓝 0) := by
    have hEq (j : ℕ) :
        (∫ z,‖F z‖^2 ∂μ.prod (νj j)) = ∫ z,(Q j).indicator (fun z => ‖F z‖^2) z ∂μ.prod ν := by
      rw [integral_indicator (hQ j),← Measure.prod_restrict,Measure.restrict_univ]
    have hi := hF.integrable_norm_pow (p := 2) (by norm_num)
    have h0 : Tendsto (fun j => ∫ z,(Q j).indicator (fun z => ‖F z‖^2) z ∂μ.prod ν)
        atTop (𝓝 (∫ _ : Ω × T,(0:ℝ) ∂μ.prod ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖^2)
        (fun j => hi.aestronglyMeasurable.indicator (hQ j)) hi ?_ ?_
      · intro j
        filter_upwards [] with z
        by_cases hz : z ∈ Q j
        · simp [Set.indicator_of_mem hz]
        · simp [Set.indicator_of_notMem hz]
      · filter_upwards [] with z
        obtain ⟨j,hj⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ j,spanningSets ν j from by rw [iUnion_spanningSets]; exact mem_univ _)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop j] with k hk
        apply (indicator_of_notMem ?_ _).symm
        intro hz
        exact hz.2 (monotone_spanningSets ν hk hj)
    simp only [integral_zero] at h0
    simpa only [hEq,mul_zero] using h0.const_mul L
  have hSq : Tendsto (fun j => ‖hW.toLp _ - (hWj j).toLp _‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun j => by
      rw [lp_norm_sq_eq_of_ae _ _ (hDiff j)]
      exact (hTail j).2) hLim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_comm _ (hW.toLp _),dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using hSq.sqrt

end YauGap.Endpoint
