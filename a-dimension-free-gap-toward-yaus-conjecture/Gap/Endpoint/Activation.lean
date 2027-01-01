module

public import Gap.Endpoint.HeatDisplacement
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

namespace YauGap.Endpoint

open MeasureTheory Set
open scoped ENNReal

/-- A continuous logarithmic scale must spend a definite interval in any band
it crosses, even when the scale is not monotone. The upper bound on increase
in log time is all that is needed for this lower bound. -/
theorem exists_interval_in_crossed_band
    (F : ℝ → ℝ) (hF : Continuous F) {a b L H C : ℝ}
    (hab : a ≤ b) (hLH : L < H) (hC : 0 < C)
    (ha : F a ≤ L) (hb : H ≤ F b)
    (hspeed : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → F y - F x ≤ C * (y - x)) :
    ∃ start stop, start ∈ Icc a b ∧ stop ∈ Icc a b ∧
      (H - L) / C ≤ stop - start ∧ Icc start stop ⊆ {x | F x ∈ Icc L H} := by
  let upper := Icc a b ∩ F ⁻¹' {H}
  have upperCompact : IsCompact upper := isCompact_Icc.inter_right (isClosed_singleton.preimage hF)
  have upperNonempty : upper.Nonempty := by
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc hab hF.continuousOn
      (show H ∈ Icc (F a) (F b) from ⟨ha.trans hLH.le, hb⟩)
    exact ⟨x, hx, hFx⟩
  obtain ⟨stop, hstop, hfirstStop⟩ := upperCompact.exists_isLeast upperNonempty
  have hstopAB : stop ∈ Icc a b := hstop.1
  have hFstop : F stop = H := hstop.2
  let lower := Icc a stop ∩ F ⁻¹' {L}
  have lowerCompact : IsCompact lower := isCompact_Icc.inter_right (isClosed_singleton.preimage hF)
  have lowerNonempty : lower.Nonempty := by
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc hstopAB.1 hF.continuousOn
      (show L ∈ Icc (F a) (F stop) from ⟨ha, by simpa only [hFstop] using hLH.le⟩)
    exact ⟨x, hx, hFx⟩
  obtain ⟨start, hstart, hlastStart⟩ := lowerCompact.exists_isGreatest lowerNonempty
  have hstartAB : start ∈ Icc a b := ⟨hstart.1.1, hstart.1.2.trans hstopAB.2⟩
  have hFstart : F start = L := hstart.2
  refine ⟨start, stop, hstartAB, hstopAB, ?_, ?_⟩
  · have h := hspeed start hstartAB stop hstopAB hstart.1.2
    rw [hFstop, hFstart, mul_comm] at h
    exact (div_le_iff₀ hC).2 h
  · intro x hx
    have hxa : a ≤ x := hstartAB.1.trans hx.1
    constructor
    · by_contra! h
      obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc hx.2 hF.continuousOn
        (show L ∈ Icc (F x) (F stop) from ⟨h.le, by simpa only [hFstop] using hLH.le⟩)
      have hyx : x < y := lt_of_le_of_ne hy.1 (by
        intro heq
        rw [← heq] at hFy
        exact h.ne hFy)
      exact (not_lt_of_ge (hlastStart (show y ∈ lower from ⟨⟨hxa.trans hy.1, hy.2⟩, hFy⟩)))
        (hx.1.trans_lt hyx)
    · by_contra! h
      have hxstop : x < stop := lt_of_le_of_ne hx.2 (by
        intro heq
        rw [heq, hFstop] at h
        exact (lt_irrefl H) h)
      obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc hxa hF.continuousOn
        (show H ∈ Icc (F a) (F x) from ⟨ha.trans hLH.le, h.le⟩)
      exact (not_lt_of_ge (hfirstStop
        (show y ∈ upper from ⟨⟨hy.1, hy.2.trans (hx.2.trans hstopAB.2)⟩, hFy⟩)))
        (hy.2.trans_lt hxstop)

/-- The measure `dt/t` of an interval with positive endpoints is its length
in log time. -/
theorem logTime_Icc_exp {T a b : ℝ} (hab : a ≤ b) (hT : Real.exp b ≤ T) :
    logTime T (Icc (Real.exp a) (Real.exp b)) = ENNReal.ofReal (b - a) := by
  have hsub : Icc (Real.exp a) (Real.exp b) ⊆ Ioc 0 T := by
    intro x hx
    exact ⟨(Real.exp_pos _).trans_le hx.1, hx.2.trans hT⟩
  have himage : Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
    · exact intermediate_value_Icc hab Real.continuous_exp.continuousOn
  rw [logTime, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub, ← himage]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_strictMono.injective.injOn]
  have hpoint (x : ℝ) : ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (Real.exp x)⁻¹ = 1 := by
    rw [abs_of_nonneg (Real.exp_pos x).le, ← ENNReal.ofReal_mul (Real.exp_pos x).le,
      mul_inv_cancel₀ (Real.exp_ne_zero x), ENNReal.ofReal_one]
  simp only [hpoint, lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Icc]

/-- The log-speed part of the activation lower bound in (P:15). The hypotheses
on two times express crossing from below level `s` to at least level `2s`. -/
theorem logTime_crossing_lower
    (scale : ℝ → ℝ) {T a b s speed : ℝ}
    (hscale : Continuous (fun x => Real.log (scale (Real.exp x) / s)))
    (hpositive : ∀ t, 0 < t → 0 < scale t)
    (hs : 0 < s) (hab : a ≤ b) (hbT : Real.exp b ≤ T) (hspeed : 0 < speed)
    (ha : scale (Real.exp a) ≤ s) (hb : 2 * s ≤ scale (Real.exp b))
    (hspeedBound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      Real.log (scale (Real.exp y) / s) - Real.log (scale (Real.exp x) / s) ≤
        speed * (y - x)) :
    ENNReal.ofReal (Real.log 2 / speed) ≤
      logTime T {t | s ≤ scale t ∧ scale t ≤ 2 * s} := by
  have hapos : 0 < scale (Real.exp a) / s := div_pos (hpositive _ (Real.exp_pos _)) hs
  have hlogA : Real.log (scale (Real.exp a) / s) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log hapos ((div_le_iff₀ hs).2 (by simpa using ha))
  have hlogB : Real.log 2 ≤ Real.log (scale (Real.exp b) / s) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hs).2 hb)
  obtain ⟨start, stop, _, hstop, hlen, hband⟩ :=
    exists_interval_in_crossed_band _ hscale hab (Real.log_pos (by norm_num)) hspeed
      hlogA hlogB hspeedBound
  have hstartStop : start ≤ stop := by
    have hp : 0 ≤ (Real.log 2 - 0) / speed :=
      div_nonneg (by simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le) hspeed.le
    linarith
  have hsub : Icc (Real.exp start) (Real.exp stop) ⊆ {t | s ≤ scale t ∧ scale t ≤ 2 * s} := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hstartStop Real.continuous_exp.continuousOn ht
    have h := hband hz
    have hpos := div_pos (hpositive _ (Real.exp_pos z)) hs
    have hlo : (1 : ℝ) ≤ scale (Real.exp z) / s := by
      apply (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 1) hpos).1
      simpa only [Real.log_one] using h.1
    have hhi : scale (Real.exp z) / s ≤ (2 : ℝ) :=
      (Real.log_le_log_iff hpos (by norm_num)).1 h.2
    exact ⟨by simpa only [one_mul] using (le_div_iff₀ hs).1 hlo, (div_le_iff₀ hs).1 hhi⟩
  have hcut : Real.exp stop ≤ T := (Real.exp_le_exp.mpr hstop.2).trans hbT
  exact (ENNReal.ofReal_le_ofReal (by simpa only [sub_zero] using hlen)).trans
    ((logTime_Icc_exp hstartStop hcut).ge.trans (measure_mono hsub))

instance {T : ℝ} : SigmaFinite (logTime T) := by
  unfold logTime
  exact SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top

/-- Bracket activation lower bound from the retained crossing sets. The
assumption on a point of a retained set is the log-time length of the common
activation where `u = 1`, furnished by the crossing estimate. -/
theorem activation_mass_lower {Ω ι : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) [SFinite τ] (indices : Finset ι) (weight : ι → ℝ≥0∞)
    (T : ℝ) (u : ι → ℝ → Ω → ℝ≥0∞) (retained : ι → Set Ω) (length : ℝ≥0∞)
    (hu : ∀ i, Measurable (Function.uncurry (u i)))
    (hretained : ∀ i ∈ indices, MeasurableSet (retained i))
    (hcrossing : ∀ i ∈ indices, ∀ y ∈ retained i,
      length ≤ logTime T {t | u i t y = 1}) :
    length * (∑ i ∈ indices, weight i * τ (retained i)) ≤
      ∑ i ∈ indices, weight i * ∫⁻ t, ∫⁻ y, (u i t y) ^ 2 ∂τ ∂logTime T := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm length (weight i) (τ (retained i))]
  gcongr
  rw [lintegral_lintegral_swap (show AEMeasurable
    (Function.uncurry (fun t y => (u i t y) ^ 2)) ((logTime T).prod τ)
    from ((hu i).pow_const 2).aemeasurable), ← lintegral_indicator_const (hretained i hi)]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ retained i
  · rw [indicator_of_mem hy]
    have hU : Measurable (fun t => u i t y) :=
      (hu i).comp (measurable_id.prodMk (measurable_const (a := y)))
    let s : Set ℝ := {t | u i t y = 1}
    have hs : MeasurableSet s := hU (measurableSet_singleton 1)
    refine (hcrossing i hi y hy).trans ?_
    rw [← one_mul (logTime T s), ← lintegral_indicator_const hs]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ s
    · simp [indicator_of_mem ht, show u i t y = 1 from ht]
    · simp [indicator_of_notMem ht]
  · simp [indicator_of_notMem hy]

/-- The constant-mode argument for discarding the low final heat density part
of the retained sets. Here the signed integrals are the actual two heat
energies, and the two identities are mass conservation and the half-time
semigroup pairing on the restricted law. -/
theorem retained_mass_le_of_low_heat_density
    {Ω : Type*} [MeasurableSpace Ω] (ω ν : Measure Ω)
    [IsProbabilityMeasure ω] [IsFiniteMeasure ν]
    (halfHeat heat : Ω → ℝ) {bound : ℝ} (hbound : 0 ≤ bound)
    (hHalf : Integrable halfHeat ω) (hSquare : Integrable (fun x => halfHeat x ^ 2) ω)
    (hHeat : Integrable heat ν)
    (hMass : ∫ x, halfHeat x ∂ω = ν.real univ)
    (hPair : (∫ x, halfHeat x ^ 2 ∂ω) = ∫ x, heat x ∂ν)
    (hSmall : ∀ᵐ x ∂ν, heat x ≤ bound) :
    ν.real univ ≤ bound := by
  let m := ν.real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hp (x : Ω) : 0 ≤ halfHeat x ^ 2 - (2 * m) * halfHeat x + m ^ 2 := by
    nlinarith [sq_nonneg (halfHeat x - m)]
  have hnonneg : 0 ≤ ∫ x, halfHeat x ^ 2 - (2 * m) * halfHeat x + m ^ 2 ∂ω :=
    integral_nonneg hp
  have hadd : (∫ x, halfHeat x ^ 2 - (2 * m) * halfHeat x + m ^ 2 ∂ω) =
      (∫ x, halfHeat x ^ 2 - (2 * m) * halfHeat x ∂ω) + ∫ _ : Ω, m ^ 2 ∂ω :=
    integral_add (hSquare.sub (hHalf.const_mul (2 * m))) (integrable_const (m ^ 2))
  have hω : ω.real univ = 1 := by simp [Measure.real]
  rw [hadd, integral_sub hSquare (hHalf.const_mul _), integral_const_mul, hMass, integral_const,
    hω, one_smul] at hnonneg
  have hupper : ∫ x, heat x ∂ν ≤ ν.real univ * bound := by
    simpa only [integral_const, smul_eq_mul] using
      integral_mono_ae hHeat (integrable_const bound) hSmall
  by_contra! h
  have hpos : 0 < m := hbound.trans_lt h
  have hmul := mul_lt_mul_of_pos_left h hpos
  rw [hPair] at hnonneg
  change 0 ≤ (∫ x, heat x ∂ν) - 2 * m * m + m ^ 2 at hnonneg
  change (∫ x, heat x ∂ν) ≤ m * bound at hupper
  change m * bound < m * m at hmul
  nlinarith

end YauGap.Endpoint
