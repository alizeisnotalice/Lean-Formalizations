module

public import Gap.Endpoint.CommonPhysicalDensity
public import Gap.Endpoint.ActivationOverlap
public import Gap.Endpoint.ActivationMassAfterDiscard

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery
open scoped Topology ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Saturated scale of the genuine positive physical common source. -/
def CommonPhysicalSources.scale (S : CommonPhysicalSources hn p h s ι) : ℝ → Amb n → ℝ :=
  movingScale s S.U heatCutoff S.density

/-- Unaveraged growth for the actual weighted sum, before applying the
saturation. -/
theorem CommonPhysicalSources.density_growth (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {a l : ℝ} (ha : 0 < a) (hal : a ≤ l) (hl : l ≤ S.U) :
    (l/a)^(199/400 : ℝ)*(a*S.density a x) ≤ l*S.density l x := by
  rw [CommonPhysicalSources.density,ite_eq_left (show a ∈ Ioc 0 S.U from ⟨ha,hal.trans hl⟩),
    CommonPhysicalSources.density,ite_eq_left (show l ∈ Ioc 0 S.U from ⟨ha.trans_le hal,hl⟩)]
  exact common_density_rpow_growth ha hal (fun r hr => S.density_derivative hs hx
    ⟨ha.trans_le hr.1,hr.2.trans hl⟩)

/-- The derivative of the actual common scale. -/
theorem CommonPhysicalSources.scale_hasDerivAt (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) (htU : t < S.U) :
    HasDerivAt (fun r => S.scale r x)
      (96*(S.scale t x-saturatedScale s S.U heatCutoff S.density t x)/t) t := by
  have H := S.density_measurable_bounded hs hx
  have hC : ContinuousAt (fun r => S.density r x) t := by
    apply (S.density_derivative hs.le hx ⟨ht,htU.le⟩).1.continuousAt.congr
    filter_upwards [lt_mem_nhds ht,gt_mem_nhds htU] with r hr hru
    exact (ite_eq_left (show r ∈ Ioc 0 S.U from ⟨hr,hru.le⟩)).symm
  exact hasDerivAt_scaleAverage ht (half_lt_self ht) (saturatedScale_integrable hs H.2.1 H.1 (half_pos ht))
    (common_saturatedScale_continuousAt hs ht htU hC)

/-- The exact common-strip exponents of Proposition 8.3. The final estimate
controls the heat densities of both the fixed and evolving sources in (M:8). -/
theorem CommonPhysicalSources.temporal (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) :
    0 < S.scale t x ∧
      (-48 ≤ t*deriv (fun r => Real.log (S.scale r x)) t ∧
        t*deriv (fun r => Real.log (S.scale r x)) t ≤ 96) ∧
      (S.scale t x ≤ scaleCeiling s t/(2^52 : ℝ) →
        49/100 ≤ t*deriv (fun r => Real.log (S.scale r x)) t ∧
        ∀ l ∈ Ioc 0 t,
          stressHeatApply (weighted ρ) (S.weight+S.correction l) l x ≤
            (3/2)*S.scale t x/t*(t/l)^(51/100 : ℝ)) := by
  have htU' : t < S.U := by linarith only [ht,htU]
  obtain ⟨hm,hpos,hpos',_⟩ := S.density_measurable_bounded hs hx
  have hC : ContinuousAt (fun r => S.density r x) t := by
    apply (S.density_derivative hs.le hx ⟨ht,htU'.le⟩).1.continuousAt.congr
    filter_upwards [lt_mem_nhds ht,gt_mem_nhds htU'] with r hr hru
    exact (ite_eq_left (show r ∈ Ioc 0 S.U from ⟨hr,hru.le⟩)).symm
  have hmono (l : ℝ) (hl : l ∈ Icc t S.U) : t*S.density t x ≤ l*S.density l x :=
    (le_mul_of_one_le_left (mul_nonneg ht.le (hpos t ht))
      (Real.one_le_rpow ((one_le_div ht).mpr hl.1) (by norm_num : (0 : ℝ) ≤ 199/400))).trans
      (S.density_growth hs.le hx ht hl.1 hl.2)
  have hgrowth (z : ℝ) (hz : z ∈ Ioc (1 : ℝ) 2) :
      z^(199/400 : ℝ)*(t*S.density t x) ≤ (z*t)*S.density (z*t) x := by
    have hG := S.density_growth hs.le hx ht (by nlinarith only [hz.1,ht])
      ((mul_le_mul_of_nonneg_right hz.2 ht.le).trans htU)
    simpa only [mul_div_cancel_right₀ _ ht.ne'] using hG
  have hv : 0 < S.scale t x := movingScale_pos_of_raw hs hpos hm ht htU'.le hmono (hpos' t ⟨ht,htU'.le⟩)
  refine ⟨hv,movingScale_log_speed hs hpos hm ht htU' hC hmono hv,fun hSmall => ⟨?_,?_⟩⟩
  · exact common_movingScale_active_log_speed hs hpos hm ht htU hC hmono hgrowth hv hSmall
  · intro l hl
    have hlu : l ≤ S.U := hl.2.trans htU'.le
    rw [← S.density_eq_stressHeat hs.le ⟨hl.1,hlu⟩]
    have hGrow := S.density_growth hs.le hx hl.1 hl.2 htU'.le
    have hUpper := movingScale_raw_le_of_small_ceiling hs hpos hm ht htU'.le hmono hSmall
    have hB := hGrow.trans hUpper
    change _ ≤ (3/2)*S.scale t x at hB
    have hz := div_pos ht hl.1
    have hExp : (t/l)^(199/400 : ℝ) * (t/l)^(201/400 : ℝ) = t/l := by
      rw [← Real.rpow_add hz, show (199/400:ℝ)+201/400 = 1 by norm_num, Real.rpow_one]
    have heq : (t/l)^(199/400 : ℝ) * (l*((3/2)*S.scale t x/t*(t/l)^(201/400 : ℝ))) = (3/2)*S.scale t x := by
      calc
        _ = (l*((3/2)*S.scale t x/t))*((t/l)^(199/400 : ℝ) * (t/l)^(201/400 : ℝ)) := by ring
        _ = _ := by rw [hExp]; field_simp [ht.ne', hl.1.ne']
    rw [← heq] at hB
    have hTiny := le_of_mul_le_mul_left (le_of_mul_le_mul_left hB (Real.rpow_pos_of_pos hz _)) hl.1
    exact hTiny.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hl.1).mpr hl.2) (by norm_num))
      (by positivity : 0 ≤ (3/2)*S.scale t x/t))

/-- The finite common weight remains bounded at each input, even when the
number of components varies across inputs. -/
theorem CommonPhysicalSources.weight_bounded (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) :
    (∀ y, 0 ≤ S.weight y) ∧ AEStronglyMeasurable S.weight (weighted ρ) ∧
      ∀ᵐ y ∂weighted ρ, S.weight y ≤ ∑ i ∈ S.indices, S.c i*(S.component i).M^4 := by
  refine ⟨fun y => Finset.sum_nonneg (fun i hi => mul_nonneg (S.positive i hi).le
    (obstacleWeight_nonneg _ _ _)),?_,?_⟩
  · unfold CommonPhysicalSources.weight commonWeight
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => ((continuous_posPow 4).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (weightedH2Value p (S.component i).u)).sub
        aestronglyMeasurable_const)).const_mul _
  · have hW (i : ι) (hi : i ∈ S.indices) : ∀ᵐ y ∂weighted ρ,
        (S.component i).weight y ≤ (S.component i).M^4 := by
      let O := S.component i
      filter_upwards [obstacle_solution_below hn p h hs O.ε_pos.le O.obstacle_eq,O.source_bound] with y hy hz
      change (max (weightedH2Value p O.u y-O.b) 0)^4 ≤ O.M^4
      apply pow_le_pow_left₀ (le_max_right _ _)
      exact max_le ((sub_le_self _ O.b_nonneg).trans (hy.trans ((le_abs_self _).trans hz))) O.M_nonneg
    filter_upwards [S.indices.eventually_all.mpr hW] with y hy
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hy i hi) (S.positive i hi).le)

/-- The scalar stress heat of the common fixed weight is the actual heat
density of the corresponding finite positive law. -/
theorem CommonPhysicalSources.firstVariationDensity_eq (S : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) (r : ℝ) (x : Amb n) :
    firstVariationDensity ((weighted ρ).withDensity (fun y => ENNReal.ofReal (S.weight y))) r x =
      stressHeatApply (weighted ρ) S.weight r x := by
  have hw := S.weight_bounded hs
  unfold firstVariationDensity stressHeatApply
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.2.1.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (ENNReal.ofReal (S.weight y)).toReal • kernel n r x y = kernel n r x y * S.weight y
  rw [ENNReal.toReal_ofReal (hw.1 y),smul_eq_mul,mul_comm]

/-- In the central band the common obstacle scale crosses with exactly
its uniform upper log speed. The exceptional set is the actual terminal
heat density of the common fixed weight. -/
theorem CommonPhysicalSources.activation_crossing (S : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ S.U) (hTsmall : T ≤ 1/4)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hHigh : 3*s/T < firstVariationDensity
      ((weighted ρ).withDensity (fun y => ENNReal.ofReal (S.weight y))) T x) :
    ENNReal.ofReal (Real.log 2/96) ≤ logTime T {r | s ≤ S.scale r x ∧ S.scale r x ≤ 2*s} := by
  obtain ⟨hm,hPos,hPos',B,hB,hCap⟩ := S.density_measurable_bounded hs hx
  let F := fun r => S.scale r x
  have hData (r : ℝ) (hr : r ∈ Ioc 0 T) := S.temporal hs hx hr.1
    ((mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans hTU)
  have hDiff (r : ℝ) (hr : r ∈ Ioc 0 T) : DifferentiableAt ℝ F r :=
    (S.scale_hasDerivAt hs hx hr.1 (by linarith only [hr.1,hr.2,hTU])).differentiableAt
  have hLinear (r : ℝ) (hr : r ∈ Ioc 0 T) : F r ≤ (96/95)*max (2*B) (s/S.U^49)*r :=
    movingScale_linear_bound_of_bounded_density hs S.U_pos hB hr.1 hm hPos hCap
  have hK : 0 ≤ (96/95 : ℝ)*max (2*B) (s/S.U^49) :=
    mul_nonneg (by norm_num) ((show 0 ≤ 2*B by positivity).trans (le_max_left _ _))
  have hCeil : 2*s ≤ scaleCeiling s T / 2^52 := by
    have hPow : T^48 ≤ (1/4 : ℝ)^48 := pow_le_pow_left₀ hT.le hTsmall _
    have hP : 2^53 * T^48 ≤ (1 : ℝ) :=
      (mul_le_mul_of_nonneg_left hPow (by positivity : (0 : ℝ) ≤ 2^53)).trans (by norm_num)
    rw [scaleCeiling,div_div]
    apply (le_div_iff₀ (by positivity : 0 < T^48 * (2 : ℝ)^52)).2
    have hD := mul_le_mul_of_nonneg_left hP hs.le
    nlinarith only [hD]
  have hEnd : 2*s ≤ F T := by
    by_contra! hlow
    have hR := ((hData T ⟨hT,le_rfl⟩).2.2 (hlow.le.trans hCeil)).2 T ⟨hT,le_rfl⟩
    rw [div_self hT.ne',Real.one_rpow,mul_one] at hR
    have hτ := h.2.2.1.2.1
    have hProb : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    have hW := S.weight_bounded hs.le
    let B₀ := ∑ i ∈ S.indices, S.c i*(S.component i).M^4
    have hWi : Integrable S.weight (weighted ρ) := Integrable.of_bound hW.2.1 B₀
      (hW.2.2.mono fun y hy => by rw [Real.norm_of_nonneg (hW.1 y)]; exact hy)
    have hRi : Integrable (S.correction T) (weighted ρ) := by
      unfold CommonPhysicalSources.correction
      apply integrable_finsetSum
      intro i hi
      let O := S.component i
      have hG : ∀ᵐ y ∂weighted ρ, weightedH2Value p (O.auxiliary T) y ≤ O.M := by
        apply intrinsicAuxiliaryGraph_le_const
        filter_upwards [O.source_bound,Lp.coeFn_abs (weightedH2Value p O.q)] with y hy hz
        exact hz.trans_le hy
      exact ((obstacleWeight_integrable p h (O.auxiliary T) 0 O.M hG).const_mul _).const_mul _
    have hRp (y : Amb n) : 0 ≤ S.correction T y := Finset.sum_nonneg fun i hi =>
      mul_nonneg (S.positive i hi).le (mul_nonneg
        (by unfold commonAuxiliaryCorrectionCoeff; positivity) (obstacleWeight_nonneg _ _ _))
    have hLe := stressHeatApply_mono hn hT hx hτ hWi (hWi.add hRi)
      (Eventually.of_forall fun y => le_add_of_nonneg_right (hRp y))
    rw [S.firstVariationDensity_eq hs.le] at hHigh
    have hFinal := (div_lt_iff₀ hT).mp (hHigh.trans_le (hLe.trans hR))
    change _ < (3/2*F T/T)*T at hFinal
    rw [div_mul_cancel₀ _ hT.ne'] at hFinal
    linarith only [hFinal,hlow]
  exact logTime_crossing_of_derivative F hT hs hK (by norm_num)
    (fun _ hr => (hData _ hr).1) hLinear hDiff (fun _ hr => (hData _ hr).2.1.2) hEnd

end YauGap.Endpoint
