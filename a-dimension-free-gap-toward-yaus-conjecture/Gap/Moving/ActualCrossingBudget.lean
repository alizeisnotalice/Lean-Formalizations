module

public import Gap.Moving.CrossingChangeVariables
public import Gap.Moving.CrossingLogEnergyActual
public import Gap.Moving.ActualBandJointMeasure

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Function
open scoped ENNReal InnerProductSpace ContDiff

namespace YauGap.Moving

set_option maxHeartbeats 900000 in
/-- The actual weighted crossing estimate (W:4), reduced to the precise
(W:3) scale gradient integral, with its log-time and original weight. -/
theorem actual_crossing_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) (hSmall : 2*(2^52 : ℝ)*T^48 ≤ 1) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
    ∃ c : ℝ × Amb n → ℝ, Measurable c ∧
      (∀ α x, 0 < c (α,x) →
        α ∈ Icc (1:ℝ) 2 ∧ ‖x‖ = Real.sqrt n ∧ c (α,x) ∈ Ioc 0 T ∧ v (c (α,x)) x = α*s) ∧
      (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
        ∀ t ∈ Ioc 0 T, v t x = α*s → c (α,x) = t) ∧
      (∫⁻ α in Icc (1:ℝ) 2, ∫⁻ x, centralCrossingCost A v c (α,x) ∂σ) ≤
        ENNReal.ofReal ((s^2)⁻¹) * ∫⁻ w in Iic (Real.log T),
          ∫⁻ x, ENNReal.ofReal ⟪A x (gradS (v (Real.exp w)) x),gradS (v (Real.exp w)) x⟫_ℝ
            ∂σ.restrict (centralBand 1 2 s v (Real.exp w)) := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := obstacleMeasure τ b (weightedH2Value p u)
  let I := Iic (Real.log T)
  obtain ⟨c,hc,hc₁,hc₂⟩ := actual_central_crossing_measurable hn p pair hs hε hb hM u q hq hq₀ hu hTU hSmall
  refine ⟨c,hc,hc₁,hc₂,?_⟩
  let F := centralCrossingCost A v c
  have hσ₀ := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hσ₀
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := obstacleMeasure_support p pair u b
  have hAc : ∀ᵐ x ∂σ, Admissible x (A x) :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.2.2.1
  have hF : Measurable F := centralCrossingCost_measurable (ρ := ρ) pair.2.1 v hc
  change (∫⁻ α in Icc (1:ℝ) 2, ∫⁻ x, F (α,x) ∂σ) ≤ _
  rw [lintegral_lintegral_swap (f := fun α x => F (α,x)) hF.aemeasurable]
  obtain ⟨B,hB,hB'⟩ := exists_measurable_actual_band hn p pair hs hε hb hM u q hq hq₀ hu
    1 2 T hTU
  let D := {r : ℝ × Amb n | (Real.exp r.1,r.2) ∈ B}
  let G := fun r : ℝ × Amb n => ENNReal.ofReal (movingScaleEnergy A v (Real.exp r.1) r.2)
  let H := D.indicator G
  have hm : Measurable (fun r : ℝ × Amb n => (Real.exp r.1,r.2)) :=
    (Real.measurable_exp.comp measurable_fst).prodMk measurable_snd
  have hD : MeasurableSet D := hB.preimage hm
  have hG : Measurable G := by
    have hG₀ := (movingScaleSpaceJet_measurable v).comp hm
    have hAz := (pair.2.1.continuous.measurable.comp measurable_snd).prodMk hG₀
    have hForm : Measurable (fun r : ℝ × Amb n => A r.2 (movingScaleSpaceJet v (Real.exp r.1,r.2))) :=
      (show Continuous (fun p : End n × Amb n => p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp hAz
    exact ENNReal.measurable_ofReal.comp (hForm.inner (𝕜 := ℝ) hG₀)
  have hH : Measurable H := hG.indicator hD
  have ht (w : ℝ) (hw : w ∈ I) : Real.exp w ∈ Ioc (0:ℝ) T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le hT).mp hw⟩
  have hBand (w : ℝ) (hw : w ∈ I) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (w,x) ∈ D ↔ v (Real.exp w) x/s ∈ Icc (1:ℝ) 2 := by
    change (Real.exp w,x) ∈ B ↔ _
    rw [hB' (Real.exp w) (ht w hw) x hx]
    unfold centralBand
    simp only [one_mul,mem_ofPred_eq,mem_Icc]
    have he : (1:ℝ) ≤ v (Real.exp w) x/s ↔ s ≤ v (Real.exp w) x := by rw [le_div_iff₀ hs,one_mul]
    exact and_congr he.symm (div_le_iff₀ hs).symm
  have hInside (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫⁻ w in {w ∈ I | v (Real.exp w) x/s ∈ Icc (1:ℝ) 2}, G (w,x)) =
        ∫⁻ w in I, H (w,x) := by
    let P := {w : ℝ | (w,x) ∈ D}
    have hP : MeasurableSet P := hD.preimage (measurable_id.prodMk measurable_const)
    have he : {w ∈ I | v (Real.exp w) x/s ∈ Icc (1:ℝ) 2} = I ∩ P := by
      ext w
      change (w ∈ I ∧ v (Real.exp w) x/s ∈ Icc (1:ℝ) 2) ↔ (w ∈ I ∧ (w,x) ∈ D)
      by_cases hw : w ∈ I
      · simp only [hw,true_and]; exact (hBand w hw x hx).symm
      · simp [hw]
    rw [he,inter_comm I P,← Measure.restrict_restrict hP,← lintegral_indicator hP]
    apply lintegral_congr
    intro w
    unfold H
    by_cases hw : w ∈ P
    · rw [indicator_of_mem hw,indicator_of_mem (show (w,x) ∈ D from hw)]
    · rw [indicator_of_notMem hw,indicator_of_notMem (show (w,x) ∉ D from hw)]
  have hBound : (∫⁻ x, (∫⁻ α in Icc (1:ℝ) 2, F (α,x)) ∂σ) ≤
      ∫⁻ x, ENNReal.ofReal ((s^2)⁻¹)*(∫⁻ w in I, H (w,x)) ∂σ := by
    apply lintegral_mono_ae
    filter_upwards [hσ,hAc] with x hx hAx
    have he := actual_crossing_log_time_change_variables hn p pair hs hε hb hM u q hq hq₀ hu
      hT hTU hSmall hx hAx c (fun α ha => (hc₁ α x ha).2.2) (fun α ha t ht h => hc₂ α ha x hx t ht h)
    change (∫⁻ α in Icc (1:ℝ) 2, F (α,x)) ≤
      ENNReal.ofReal ((s^2)⁻¹)*(∫⁻ w in {w ∈ I | v (Real.exp w) x/s ∈ Icc (1:ℝ) 2}, G (w,x)) at he
    rw [hInside x hx] at he
    exact he
  refine hBound.trans_eq ?_
  have hN : ENNReal.ofReal ((s^2)⁻¹) ≠ (∞:ℝ≥0∞) := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hN,← lintegral_lintegral_swap (f := fun w x => H (w,x)) hH.aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic] with w hw
  let t := Real.exp w
  have ht' := ht w hw
  have htU' : t < ε^2/32 := by have := ht'.1; have := ht'.2; linarith
  let Γ := centralBand 1 2 s v t
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  rw [Metric.mem_sphere,dist_zero_right] at hx₀
  have hv := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht'.1 htU'.le hx₀).2.2.1.continuous.measurable
  have hΓ : MeasurableSet Γ := (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
  change (∫⁻ x, H (w,x) ∂σ) =
    ∫⁻ x, ENNReal.ofReal ⟪A x (gradS (v t) x),gradS (v t) x⟫_ℝ ∂σ.restrict Γ
  rw [← lintegral_indicator hΓ]
  apply lintegral_congr_ae
  filter_upwards [hσ] with x hx
  have hh : (w,x) ∈ D ↔ x ∈ Γ := hB' t ht' x hx
  have hJet := (actual_movingScale_joint_jets hn p pair (b := b) hs hε hM u q hq hu ht'.1 htU' x).1
  by_cases h : x ∈ Γ
  · unfold H
    rw [indicator_of_mem (hh.mpr h),indicator_of_mem h]
    unfold G movingScaleEnergy
    rw [show (movingScaleSpaceJet v (Real.exp w,x)) = gradS (v t) x from hJet]
  · unfold H
    rw [indicator_of_notMem (fun h' => h (hh.mp h')),indicator_of_notMem h]

end YauGap.Moving
