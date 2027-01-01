module

public import Gap.Endpoint.TemporalActivation
public import Gap.Moving.ActualTemporalScale
public import Gap.Endpoint.WeakHeatPrimitiveBound

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Moving Geometry Selection Heat
open scoped Topology ENNReal ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual saturated scale starts below any fixed positive band.
The near-zero linear upper bound only uses a bounded raw density and
chooses no dimension-dependent activation time constant. -/
theorem movingScale_linear_bound_of_bounded_density {Ω : Type*} {x : Ω}
    {d : ℝ → Ω → ℝ} {s U B t : ℝ} (hs : 0 < s) (hU : 0 < U) (_hB : 0 ≤ B) (ht : 0 < t)
    (hm : Measurable (fun l => d l x)) (hpos : ∀ l > 0, 0 ≤ d l x)
    (hBound : ∀ l ∈ Ioc 0 U, d l x ≤ B) :
    movingScale s U heatCutoff d t x ≤ (96/95) * max (2*B) (s/U^49) * t := by
  apply scaleAverage_linear_upper ht (saturatedScale_integrable hs hpos hm ht)
  intro l hlt
  have hl := ht.trans hlt
  have hCeil := scaleCeiling_pos hs hl
  by_cases hLU : l ≤ U
  · rw [saturatedScale, ite_eq_left hLU]
    let r := l*d l x/scaleCeiling s l
    have hr : 0 ≤ r := div_nonneg (mul_nonneg hl.le (hpos l hl)) hCeil.le
    have hCut : heatCutoff r ≤ 2*r := by
      by_cases hhalf : r ≤ 1/2
      · rw [heatCutoff_eq_id hr hhalf]
        linarith
      · linarith only [heatCutoff_le_one r, lt_of_not_ge hhalf]
    have he := mul_le_mul_of_nonneg_left hCut hCeil.le
    change scaleCeiling s l * heatCutoff (l*d l x/scaleCeiling s l) ≤ _ at he
    apply he.trans
    have he' : scaleCeiling s l*(2*r) = 2*d l x*l := by
      dsimp only [r]
      field_simp [hCeil.ne']
    rw [he']
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hBound l ⟨hl,hLU⟩)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (le_max_left _ _)) hl.le
  · rw [saturatedScale, ite_eq_right hLU]
    have hp := pow_le_pow_left₀ hU.le (le_of_not_ge hLU) 49
    have hP : s / l^49 ≤ s / U^49 := div_le_div_of_nonneg_left hs.le (by positivity) hp
    have he : scaleCeiling s l = (s/l^49)*l := by
      unfold scaleCeiling
      field_simp [hl.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right (hP.trans (le_max_right _ _)) hl.le

theorem actual_raw_activation_density_bounded (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0) :
    ∃ B ≥ 0, ∀ r ∈ Ioc 0 (ε^2/32), ∀ x, ‖x‖ = Real.sqrt n →
      actualScaleInput hn p h hε b u q r x ≤ B := by
  let U := ε^2/32
  let C := auxiliaryCorrectionCoeff ε
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let R r := auxiliaryQuartic C r p
    (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r)
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  let B := max p.upper 0 * (M^4+C*U^4*M^4)
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨B,hB,fun r hr x hx => ?_⟩
  have hVu : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r
  have hGV : ∀ᵐ y ∂τ, weightedH2Value p G y ≤ M := by
    apply intrinsicAuxiliaryGraph_le_const
    filter_upwards [hq,Lp.coeFn_abs (weightedH2Value p q)] with y hqy hy
    exact hy.trans_le hqy
  have hBound : ∀ᵐ y ∂round n, ρ y * (W y + R r y) ≤ B := by
    have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    filter_upwards [hAC hVu,hAC hGV,round_support n] with y hy hu' hrad
    have hW : W y ≤ M^4 := by
      change (max (weightedH2Value p u y-b) 0)^4 ≤ M^4
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hy,hb]) hM) _
    have hR : R r y ≤ C*U^4*M^4 := by
      change C*r^4*(max (weightedH2Value p G y-0) 0)^4 ≤ _
      rw [sub_zero]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 4) hC
      · exact pow_le_pow_left₀ (le_max_right _ _) (max_le hu' hM) _
      · exact pow_nonneg (le_max_right _ _) _
      · positivity
    have hR₀ : 0 ≤ R r y := by unfold R auxiliaryQuartic obstacleWeight; positivity
    have hW₀ : 0 ≤ W y := obstacleWeight_nonneg _ _ _
    exact mul_le_mul ((p.le_upper y hrad).trans (le_max_left _ _))
      (add_le_add hW hR) (add_nonneg hW₀ hR₀) (le_max_right _ _)
  have hSrc : Integrable (fun y => ρ y*(W y+R r y)) (round n) := by
    apply Integrable.of_bound
    · have hc (a : ℝ) : Continuous (fun z : ℝ => (max (z-a) 0)^4) :=
        (((continuous_id.sub continuous_const).max continuous_const).pow 4)
      have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
      have hWm := (hc b).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (weightedH2Value p u)).mono_ac hAC)
      have hRm := ((hc 0).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (weightedH2Value p G)).mono_ac hAC)).const_mul (C*r^4)
      exact h.1.continuous.aestronglyMeasurable.mul (hWm.add hRm)
    · filter_upwards [hBound,round_support n] with y hy hrad
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hy
      · exact mul_nonneg (h.2.2.2 y hrad).1.le
          (add_nonneg (obstacleWeight_nonneg _ _ _) (by unfold R auxiliaryQuartic obstacleWeight; positivity))
  rw [actualScaleInput_eq hn p h hε b u q hr]
  have he : actualMovingDensity hn p h hε b u q r x =
      heatApply (Heat.kernel n) r (fun y => ρ y*(W y+R r y)) x := by
    unfold actualMovingDensity stressHeatApply
    rw [weighted_integral_eq_mul h,heatApply,ite_eq_right hr.1.ne']
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by
      dsimp only [Pi.add_apply]
      ring
  rw [he]
  exact (round_heat_apply_mono_ae hn hr.1 hx hSrc (integrable_const B) hBound).trans_eq
    (round_heat_apply_const hn hr.1.le hx B)

/-- Actual log-time crossing for the single obstacle receiver. The
terminal lower input is checked against the true heat density and the
small ceiling regime of the actual temporal-scale theorem. -/
theorem actual_single_obstacle_logTime_activation (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M T : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) (hTsmall : T ≤ 1/4)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hHigh : 3*s/T < stressHeatApply (weighted ρ) (obstacleWeight b (weightedH2Value p u)) T x) :
    let v := fun r => movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) r x
    ENNReal.ofReal (Real.log 2/96) ≤ logTime T {r | s ≤ v r ∧ v r ≤ 2*s} := by
  let U := ε^2/32
  let d := actualScaleInput hn p h hε b u q
  let v := fun r => movingScale s U heatCutoff d r x
  have hU : 0 < U := by unfold U; positivity
  let H := fun r => actualMovingDensity hn p h hε b u q r x
  have hH (r : ℝ) (hr : r ∈ Ioc 0 U) : DifferentiableAt ℝ H r :=
    (actual_moving_normal_score hn p h hs.le hε hb hM u q hq hu hr.1 hr.2 hx).1.1
  have hHd (r : ℝ) (hr : r ∈ Ioc 0 U) : d r x = H r :=
    actualScaleInput_eq hn p h hε b u q hr
  have hpos (r : ℝ) (hr : 0 < r) : 0 ≤ d r x := by
    by_cases hru : r ∈ Ioc 0 U
    · rw [hHd r hru]
      exact (actualMovingDensity_positive hn p h hs.le hε hM u q hq hq₀ hu hr hx).le
    · exact le_of_eq (ite_eq_right hru).symm
  have hCont : ContinuousOn H (Ioc 0 U) := fun r hr => (hH r hr).continuousAt.continuousWithinAt
  have hm : Measurable (fun r => d r x) :=
    hCont.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hDiff (r : ℝ) (hr : r ∈ Ioc 0 T) : DifferentiableAt ℝ v r := by
    have hru : r < U := by change 2*T ≤ U at hTU; linarith only [hr.1,hr.2,hTU]
    have hdc : ContinuousAt (fun t => d t x) r := by
      apply (hH r ⟨hr.1,hru.le⟩).continuousAt.congr
      filter_upwards [lt_mem_nhds hr.1,Iio_mem_nhds hru] with t ht₀ htU
      exact (hHd t ⟨ht₀,htU.le⟩).symm
    have hceil : ContinuousAt (scaleCeiling s) r := continuousAt_const.div (continuousAt_id.pow _)
      (pow_ne_zero _ hr.1.ne')
    have hsc : ContinuousAt (fun l => saturatedScale s U heatCutoff d l x) r := by
      have hCont' : ContinuousAt (fun l => scaleCeiling s l * heatCutoff
          (l * d l x / scaleCeiling s l)) r :=
        hceil.mul ((hasDerivAt_heatCutoff _).continuousAt.comp
          ((continuousAt_id.mul hdc).div hceil (scaleCeiling_pos hs hr.1).ne'))
      apply hCont'.congr
      filter_upwards [Iio_mem_nhds hru] with l hl
      simp [saturatedScale, ite_eq_left (mem_Iio.mp hl).le]
    exact (hasDerivAt_scaleAverage hr.1 (half_lt_self hr.1)
      (saturatedScale_integrable hs hpos hm (half_pos hr.1)) hsc).differentiableAt
  have hData (r : ℝ) (hr : r ∈ Ioc 0 T) := actual_temporal_moving_scale hn p h hs hε hb hM u q hq
    hq₀ hu hr.1 ((mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0 : ℝ) ≤ 2)).trans hTU) hx
  obtain ⟨B,hB,hF⟩ := actual_raw_activation_density_bounded hn p h hs hε hb hM u q hq hu
  have hLinear (r : ℝ) (hr : r ∈ Ioc 0 T) :
      v r ≤ (96/95) * max (2*B) (s/U^49) * r :=
    movingScale_linear_bound_of_bounded_density hs hU hB hr.1 hm hpos
      (fun l hl => hF l hl x hx)
  have hK : 0 ≤ (96/95 : ℝ) * max (2*B) (s/U^49) :=
    mul_nonneg (by norm_num) ((show 0 ≤ 2*B by positivity).trans (le_max_left _ _))
  have hCeil : 2*s ≤ scaleCeiling s T / 2^52 := by
    have hPow : T^48 ≤ (1/4 : ℝ)^48 := pow_le_pow_left₀ hT.le hTsmall _
    have hP : 2^53 * T^48 ≤ (1 : ℝ) :=
      (mul_le_mul_of_nonneg_left hPow (by positivity : (0 : ℝ) ≤ 2^53)).trans (by norm_num)
    rw [scaleCeiling,div_div]
    apply (le_div_iff₀ (by positivity : 0 < T^48 * (2 : ℝ)^52)).2
    have hD := mul_le_mul_of_nonneg_left hP hs.le
    nlinarith only [hD]
  have hEnd : 2*s ≤ v T := by
    by_contra! hlow
    have hA := (hData T ⟨hT,le_rfl⟩).2.2 (hlow.le.trans hCeil)
    have hB := hA.2 T ⟨hT,le_rfl⟩
    rw [div_self hT.ne', Real.one_rpow, mul_one] at hB
    have hB' := (le_div_iff₀ hT).1 hB
    have hH' := (div_lt_iff₀ hT).1 hHigh
    change _ ≤ (3/2:ℝ) * v T at hB'
    linarith only [hB',hH',hlow]
  exact logTime_crossing_of_derivative v hT hs hK (by norm_num)
    (fun _ hr => (hData _ hr).1) hLinear hDiff (fun _ hr => (hData _ hr).2.1.2) hEnd

end YauGap.Endpoint
