module

public import Gap.Endpoint.ActivationCutoffs
public import Gap.Endpoint.RetainedBands
public import Gap.Moving.LogBandLength

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Geometry Selection
open scoped ENNReal

/-- Positive logarithmic time is the ordinary Lebesgue law in the log coordinate. -/
theorem logTime_eq_log_coordinate {T : ℝ} (S : Set ℝ) (hS : MeasurableSet S) :
    logTime T S = volume {ℓ : ℝ | Real.exp ℓ ∈ S ∧ Real.exp ℓ ≤ T} := by
  let L := {ℓ : ℝ | Real.exp ℓ ∈ S ∧ Real.exp ℓ ≤ T}
  have hL : MeasurableSet L := (hS.inter measurableSet_Iic).preimage Real.continuous_exp.measurable
  have hImage : Real.exp '' L = S ∩ Ioc 0 T := by
    refine Subset.antisymm ?_ ?_
    · rintro t ⟨ℓ,hℓ,rfl⟩
      exact ⟨hℓ.1,Real.exp_pos ℓ,hℓ.2⟩
    · intro t ht
      have he := Real.exp_log ht.2.1
      refine ⟨Real.log t, ?_,he⟩
      change Real.exp (Real.log t) ∈ S ∧ Real.exp (Real.log t) ≤ T
      rw [he]
      exact ⟨ht.1,ht.2.2⟩
  rw [logTime,withDensity_apply _ hS,Measure.restrict_restrict hS,← hImage]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hL
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_strictMono.injective.injOn]
  have hIntegrand (ℓ : ℝ) : ENNReal.ofReal |Real.exp ℓ| * ENNReal.ofReal (Real.exp ℓ)⁻¹ = 1 := by
    rw [abs_of_nonneg (Real.exp_pos ℓ).le, ← ENNReal.ofReal_mul (Real.exp_pos ℓ).le,
      mul_inv_cancel₀ (Real.exp_ne_zero ℓ),ENNReal.ofReal_one]
  simp only [hIntegrand,lintegral_const,one_mul,Measure.restrict_apply_univ]
  rfl

/-- At a fixed amplitude, at most three dyadic labels occur in the entire
larger common-marker window from (P:14). -/
theorem card_active_dyadic_amplitude (indices : Finset ℕ) (a : ℝ) :
    (indices.filter (fun i => a/amplitudeLevel i ∈ Icc (1/2 : ℝ) 3)).card ≤ 3 := by
  classical
  let S := indices.filter (fun i => a/amplitudeLevel i ∈ Icc (1/2 : ℝ) 3)
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj : j ∈ S := S.min'_mem hS
    have hJ := (Finset.mem_filter.mp hj).2
    have hJa : a ≤ 3 * amplitudeLevel j := (div_le_iff₀ (amplitudeLevel_pos j)).mp hJ.2
    have hsub : S ⊆ Finset.Icc j (j+2) := by
      intro i hi
      have hI := (Finset.mem_filter.mp hi).2
      have hij : j ≤ i := S.min'_le _ hi
      have hIA : (1/2 : ℝ)*amplitudeLevel i ≤ a := (le_div_iff₀ (amplitudeLevel_pos i)).mp hI.1
      have hi' : i ≤ j+2 := by
        by_contra! h
        have hPower : amplitudeLevel (j+3) = 8 * amplitudeLevel j := by
          change (2 : ℝ)^(j+3)/2 = 8 * (2^j/2)
          rw [pow_add]
          ring
        have hLev := amplitudeLevel_strictMono.monotone (show j+3 ≤ i by omega)
        rw [hPower] at hLev
        linarith only [hLev,hIA,hJa,amplitudeLevel_pos j]
      exact Finset.mem_Icc.mpr ⟨hij,hi'⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · change S.card ≤ 3
    rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty]
    decide

/-- A jointly measurable five-variable marker has bounded pointwise
log-time overlap once the actual moving-scale band has bounded length.
The bound counts only amplitude labels that can contribute at this point. -/
theorem activation_overlap_of_log_band {Ω : Type*} [MeasurableSpace Ω]
    (indices : Finset ℕ) (a : Ω → ℝ) (ctx : ℕ → ℝ → Ω → Fin 5 → ℝ)
    (v : ℕ → ℝ → Ω → ℝ) (x : Ω) {K s T C : ℝ}
    (hK : 0 < K) (hs : 0 < s)
    (hCtxA : ∀ i t, ctx i t x 0 = a x/amplitudeLevel i)
    (hCtxV : ∀ i t, ctx i t x 4 = v i t x/s)
    (hMeas : ∀ i ∈ indices, MeasurableSet {t | t ∈ Ioc 0 T ∧ s/2 ≤ v i t x ∧ v i t x ≤ 4*s})
    (hLen : ∀ i ∈ indices, volume {ℓ : ℝ | Real.exp ℓ ≤ T ∧
      s/2 ≤ v i (Real.exp ℓ) x ∧ v i (Real.exp ℓ) x ≤ 4*s} ≤ ENNReal.ofReal C) :
    (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (activationWeight K (ctx i t x)) ∂logTime T) ≤
      (3 : ℝ≥0∞)*ENNReal.ofReal C := by
  classical
  let S := indices.filter (fun i => a x/amplitudeLevel i ∈ Icc (1/2 : ℝ) 3)
  let I i := ∫⁻ t, ENNReal.ofReal (activationWeight K (ctx i t x)) ∂logTime T
  have hSum : (∑ i ∈ S, I i) = ∑ i ∈ indices, I i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hiS
    have hNot : a x/amplitudeLevel i ∉ Icc (1/2 : ℝ) 3 :=
      fun h => hiS (Finset.mem_filter.mpr ⟨hi,h⟩)
    change (∫⁻ t, ENNReal.ofReal (activationWeight K (ctx i t x)) ∂logTime T)=0
    refine Eq.trans (lintegral_congr (g := fun _ => 0) ?_) lintegral_zero
    intro t
    have hZero : activationWeight K (ctx i t x) = 0 := by
      by_contra hnz
      obtain ⟨hamp,_,_,_,_⟩ := activationWeight_support hK hnz
      rw [hCtxA] at hamp
      exact hNot ⟨by linarith only [hamp.1],by linarith only [hamp.2]⟩
    rw [hZero,ENNReal.ofReal_zero]
  have hPoint (i : ℕ) (hi : i ∈ S) : I i ≤ ENNReal.ofReal C := by
    have hi' := (Finset.mem_filter.mp hi).1
    let B := {t | t ∈ Ioc 0 T ∧ s/2 ≤ v i t x ∧ v i t x ≤ 4*s}
    have hB : MeasurableSet B := hMeas i hi'
    have hTime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    have hDom : ∀ᵐ t ∂logTime T, ENNReal.ofReal (activationWeight K (ctx i t x)) ≤
        B.indicator (fun _ => (1 : ℝ≥0∞)) t := by
      filter_upwards [hTime] with t htTime
      by_cases ht : t ∈ B
      · rw [indicator_of_mem ht,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (activationWeight_le_one _ _).2
      · rw [indicator_of_notMem ht]
        have hZero : activationWeight K (ctx i t x) = 0 := by
          by_contra hnz
          have hsc := (activationWeight_support hK hnz).2.2.2.2
          rw [hCtxV] at hsc
          exact ht ⟨htTime,by have := (lt_div_iff₀ hs).mp hsc.1; linarith only [this],
            ((div_lt_iff₀ hs).mp hsc.2).le⟩
        rw [hZero,ENNReal.ofReal_zero]
    exact (lintegral_mono_ae hDom).trans (by
      rw [lintegral_indicator_const hB,one_mul,logTime_eq_log_coordinate B hB]
      have hSub : {ℓ : ℝ | Real.exp ℓ ∈ B ∧ Real.exp ℓ ≤ T} ⊆
          {ℓ : ℝ | Real.exp ℓ ≤ T ∧ s/2 ≤ v i (Real.exp ℓ) x ∧ v i (Real.exp ℓ) x ≤ 4*s} :=
        fun _ hℓ => ⟨hℓ.2,hℓ.1.2⟩
      exact (measure_mono hSub).trans (hLen i hi'))
  change (∑ i ∈ indices, I i) ≤ _
  rw [← hSum]
  calc
    _ ≤ ∑ _i ∈ S, ENNReal.ofReal C := Finset.sum_le_sum hPoint
    _ = (S.card : ℝ≥0∞)*ENNReal.ofReal C := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast card_active_dyadic_amplitude indices (a x)) le_rfl

/-- Pointwise marker overlap for the actual family of quartic obstacle
moving scales. The only numerical cost is the occupancy of the fixed
scale window and the count of dyadic amplitude labels. -/
theorem actual_quartic_activation_overlap {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M K T : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M) (hK : 0 < K)
    (hT : 2*T ≤ ε^2/32) (indices : Finset ℕ) (u q : ℕ → RoundDomain n)
    (hq : ∀ i ∈ indices, ∀ᵐ y ∂weighted ρ, |weightedH2Value p (q i) y| ≤ M)
    (hq₀ : ∀ i ∈ indices, weightedH2Value p (q i) ≠ 0)
    (hu : ∀ i ∈ indices, ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε (u i) y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) (q i)) y)
      (obstacleZ p h s ε (u i) y - obstacleZ p h s ε (q i) y) = 0)
    (a : Amb n → ℝ) (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hCtxA : ∀ i t, ctx i t x 0 = a x/amplitudeLevel i)
    (hCtxV : ∀ i t, ctx i t x 4 = movingScale s (ε^2/32) heatCutoff
      (actualScaleInput hn p h hε b (u i) (q i)) t x/s) :
    (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (activationWeight K (ctx i t x)) ∂logTime T) ≤
      (3 : ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52 : ℝ)*8)/48) := by
  let v i := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b (u i) (q i))
  apply activation_overlap_of_log_band indices a ctx v x hK hs hCtxA hCtxV
  · intro i hi
    let g := fun t : ℝ => v i t x
    have hg : ContinuousOn g (Ioc 0 T) := by
      intro t ht
      have ht' : t < ε^2/32 := by linarith only [ht.1,ht.2,hT]
      exact (actual_moving_scale_hasDerivAt hn p h hs hε hb hM (u i) (q i) (hq i hi) (hu i hi)
        ht.1 ht' hx).continuousAt.continuousWithinAt
    have hG : Measurable ((Ioc 0 T).piecewise g (fun _ => 0)) :=
      hg.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
    have hSet : {t | t ∈ Ioc 0 T ∧ s/2 ≤ v i t x ∧ v i t x ≤ 4*s} =
        Ioc 0 T ∩ ((Ioc 0 T).piecewise g (fun _ => 0)) ⁻¹' Icc (s/2) (4*s) := by
      ext t
      change (t ∈ Ioc 0 T ∧ s/2 ≤ v i t x ∧ v i t x ≤ 4*s) ↔
        t ∈ Ioc 0 T ∧ ((Ioc 0 T).piecewise g (fun _ => 0)) t ∈ Icc (s/2) (4*s)
      by_cases ht : t ∈ Ioc 0 T
      · rw [piecewise_eq_of_mem _ _ _ ht]
        rfl
      · simp only [ht,false_and]
    rw [hSet]
    exact measurableSet_Ioc.inter (measurableSet_Icc.preimage hG)
  · intro i hi
    have hL := actual_log_band_length hn p h hs hε hb hM (u i) (q i) (hq i hi) (hq₀ i hi) (hu i hi)
      (c₀ := 1/2) (C₀ := 4) (by norm_num) (by norm_num) hT hx
    have hLeft : s/2 = (1/2 : ℝ)*s := by ring
    have hRight : (2^52 : ℝ)*4/(1/2) = (2^52 : ℝ)*8 := by ring
    rw [hLeft]
    simpa only [v,hRight,show (4 : ℝ)/(1/2)=8 by norm_num] using hL

end YauGap.Endpoint
