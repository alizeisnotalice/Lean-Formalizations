module

public import Gap.Angular.ActualHighCutoffJet
public import Gap.Angular.CutoffTransitionCost
public import Gap.Angular.ActualSingleMovingVector

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology NNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- The high-cutoff rank-one source satisfies the actual (W16) local
bound. Its extra cost is supported on the dyadic piece of the physical
high transition. -/
theorem actual_high_band_vector_dual :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
      (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
      {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
      (j : ℤ), (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
      let χ := movingDualBandCutoff s v j
      let H x := 1-sharpHighMovingCutoff s t v x
      let dH x := -gradS (sharpHighMovingCutoff s t v) x
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let S := v ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)
      let B := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
      let J := (2:ℝ)^j*s*(∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ)
      let I := (2:ℝ)^j*s/t*(∫ x in S∩B,W x ∂weighted ρ)
      RankOne.DualBound t (fun x ↦ (χ x*ρ x) • A x (H x • dW x+W x • dH x)) (Real.sqrt (D*(J+I))) := by
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(192*Real.exp 1935000)
  let g := 68*(L:ℝ)/Real.log 2
  have hg : 0 ≤ g := by unfold g; exact div_nonneg (mul_nonneg (by norm_num) L.coe_nonneg) (Real.log_pos (by norm_num)).le
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨2*(K+g^2*K),by positivity,?_⟩
  intro n hn ρ A p h s ε b M hs hε hb hM u q hq hq₀ hu t ht htU j hsmall
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
  let χ := movingDualBandCutoff s v j
  let H x := 1-sharpHighMovingCutoff s t v x
  let dH x := -gradS (sharpHighMovingCutoff s t v) x
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  let S := v ⁻¹' Icc (c*s) (C*s)
  let B := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
  let J := (2:ℝ)^j*s*(∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ)
  let I := (2:ℝ)^j*s/t*(∫ x in S∩B,W x ∂weighted ρ)
  let e := (g^2/t)*(∫ x in S∩B,W x ∂weighted ρ)
  obtain ⟨hH,_,hGH,hSH⟩ := actual_single_high_cutoff_jet hn p h hs hε hb hM u q hq hq₀ hu ht htU hL
  change VolumeHOne H dH at hH
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  have hWm := hW.1.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul p.weighted_le)
  have hWB : ∀ᵐ x ∂weighted ρ, 0 ≤ W x ∧ W x ≤ M^4 := huB.mono fun x hx ↦ by
    refine ⟨obstacleWeight_nonneg _ _ _,pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ hM) _⟩
    linarith only [hx,hb]
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv := (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hz)).2.2.1.continuous
  have hS : MeasurableSet S := isClosed_Icc.measurableSet.preimage hv.measurable
  have hB : MeasurableSet B := isClosed_Icc.measurableSet.preimage hv.measurable
  have hHm : Measurable H := measurable_const.sub ((sharpHighScalarCutoff_smooth (div_pos hs (pow_pos ht 18))).continuous.measurable.comp hv.measurable)
  have hχm : Measurable χ := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)
  have hχB (x : Amb n) : χ x ∈ Icc 0 1 := movingDualBandBump_bounds j _
  have hHB (x : Amb n) : H x ∈ Icc 0 1 := by
    have hH₀ := sharpHighScalarCutoff_mem_Icc (s/t^18) (v x)
    exact ⟨sub_nonneg.mpr hH₀.2,sub_le_self _ hH₀.1⟩
  have hχHB (x : Amb n) : |χ x*H x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (hχB x).1 (hHB x).1)]
    exact (mul_le_of_le_one_left (hHB x).1 (hχB x).2).trans (hHB x).2
  have hOut (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hxS : x ∉ S) : χ x = 0 := by
    by_contra hxχ
    have hv₀ := (actual_moving_log_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU hx).1
    obtain ⟨hL,hR⟩ := movingDualBandCutoff_support hs j hv₀ hxχ
    apply hxS
    exact ⟨(mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j-1)) hs.le).trans hL,
      hR.trans (mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j+1 ≤ j+3)) hs.le)⟩
  have hC : C = 8*(2:ℝ)^j := by unfold C; rw [zpow_add₀ (by norm_num),mul_comm]; norm_num
  have hc : 0 < c := zpow_pos (by norm_num) _
  have hcC : c ≤ C := zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j+3)
  have hK' : K*(2:ℝ)^j*s = (2+4/(1-(2:ℝ)^(-1/8:ℝ))^2)*(24*Real.exp 1935000)*C*s := by rw [hC]; unfold K; ring
  have hMass : 0 ≤ ∫ x in S∩B,W x ∂weighted ρ := integral_nonneg_of_ae (ae_restrict_of_ae (hWB.mono fun _ hx ↦ hx.1))
  have hI : 0 ≤ I := by unfold I; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hJ₀ : 0 ≤ ∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (obstacleRelativeEnergy_nonneg p h u b))
  have hJ : 0 ≤ J := by unfold J; positivity
  let N₁ := Real.sqrt (K*J)
  let N₂ := Real.sqrt e*Real.sqrt (K*(2:ℝ)^j*s)
  dsimp only
  intro Y hY hTY
  let E₁ x := (χ x*H x)*⟪A x (dW x),Y x⟫_ℝ
  let E₂ x := (W x*χ x)*⟪A x (dH x),Y x⟫_ℝ
  have hχH : AEStronglyMeasurable (fun x ↦ χ x*H x) (weighted ρ) := (hχm.mul hHm).aestronglyMeasurable
  have hFirstSq := actual_single_localized_vector_source_cost hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall
    hY hTY (hχm.mul hHm) hχHB
  change (∫ x in S,E₁ x ∂weighted ρ)^2 ≤ _ at hFirstSq
  have hFirst : |∫ x in S,E₁ x ∂weighted ρ| ≤ N₁*RankOne.hOne t Y := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ RankOne.hOne t Y from Real.sqrt_nonneg _))).mp
    rw [sq_abs,mul_pow,show N₁^2 = K*J by unfold N₁; exact Real.sq_sqrt (by positivity)]
    have hF := hFirstSq
    change _ ≤ ((2+4/(1-(2:ℝ)^(-1/8:ℝ))^2)*(24*Real.exp 1935000)*C*s*
      (∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ))*RankOne.hOne t Y^2 at hF
    rw [← hK'] at hF
    exact hF.trans_eq (by unfold J; ring)
  have hTr := actual_single_central_vector_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall hY hTY
  have hTest : Real.sqrt (∫ x in S,W x*‖Y x‖^2 ∂weighted ρ) ≤
      Real.sqrt (K*(2:ℝ)^j*s)*RankOne.hOne t Y := by
    have hp := Real.sqrt_le_sqrt hTr
    rw [← hK',Real.sqrt_mul (by positivity),Real.sqrt_sq (show 0 ≤ RankOne.hOne t Y from Real.sqrt_nonneg _)] at hp
    exact hp
  have hDeriv := (cutoff_transition_source_cost hn p h (S := S) hH (pow_nonneg hM 4) hg ht hWm hWB hχm.aestronglyMeasurable
    (ae_of_all _ hχB) hB ((h.2.2.1.2.1).mono hGH) ((h.2.2.1.2.1).mono hSH) (continuous_const (y := (0:RankThree n))) hY.continuous).2
  have hSecond : |∫ x in S,E₂ x ∂weighted ρ| ≤ N₂*RankOne.hOne t Y :=
    hDeriv.trans ((mul_le_mul_of_nonneg_left hTest (Real.sqrt_nonneg e)).trans_eq (by unfold N₂; ring))
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1

  have hInt (d : Amb n → Amb n) (hd : MemLp d 2 (round n)) : Integrable (fun x ↦ ⟪A x (d x),Y x⟫_ℝ) (weighted ρ) := by
    have hdτ : MemLp d 2 (weighted ρ) := (hd.smul_measure (c := ENNReal.ofReal p.upper) ENNReal.ofReal_lt_top.ne).mono_measure p.weighted_le
    let V x := (ContinuousLinearMap.adjoint (A x)) (Y x)
    have hV : Continuous V := (ContinuousLinearMap.adjoint.continuous.comp h.2.1.continuous).clm_apply hY.continuous
    have hL₂ := (memLp_roundSupport h.2.2.1.2.1 hV : MemLp V 2 (weighted ρ))
    apply (L2.integrable_inner (hdτ.toLp d) (hL₂.toLp V)).congr
    filter_upwards [hdτ.coeFn_toLp,hL₂.coeFn_toLp] with x hx hy
    rw [hx,hy]
    exact ContinuousLinearMap.adjoint_inner_right (A x) (d x) (Y x)
  have hi₁ : Integrable E₁ (weighted ρ) := (hInt dW hW.2.1).bdd_mul hχH
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hχHB x)
  have hi₂ : Integrable E₂ (weighted ρ) := (hInt dH hH.2.1).bdd_mul (hWm.mul hχm.aestronglyMeasurable)
    (by filter_upwards [hWB] with x hx; rw [Real.norm_of_nonneg (mul_nonneg hx.1 (hχB x).1)];
        exact (mul_le_of_le_one_right hx.1 (hχB x).2).trans hx.2)
  have hPair : roundVectorPair n (fun x ↦ (χ x*ρ x) • A x (H x • dW x+W x • dH x)) Y =
      (∫ x in S,E₁ x ∂weighted ρ)+∫ x in S,E₂ x ∂weighted ρ := by
    rw [← integral_add hi₁.restrict hi₂.restrict,← integral_indicator hS,weighted_integral_eq_mul h]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    by_cases hXS : x ∈ S
    · rw [Set.indicator_of_mem hXS]
      unfold E₁ E₂
      rw [map_add,map_smul,map_smul,real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
      ring
    · rw [Set.indicator_of_notMem hXS,hOut x hx hXS,zero_mul,zero_smul,inner_zero_left,mul_zero]
  rw [hPair]
  have hS₁ : N₁^2 = K*J := Real.sq_sqrt (by positivity)
  have hS₂ : N₂^2 = g^2*K*I := by
    unfold N₂
    rw [mul_pow,Real.sq_sqrt he,Real.sq_sqrt (by positivity)]
    unfold e I
    ring
  have hNN : N₁+N₂ ≤ Real.sqrt (2*(K+g^2*K)*(J+I)) := by
    apply (sq_le_sq₀ (by unfold N₁ N₂; positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 2*(N₁^2+N₂^2) := by nlinarith only [sq_nonneg (N₁-N₂)]
      _ ≤ _ := by rw [hS₁,hS₂]; nlinarith only [show 0 ≤ K*I by positivity,show 0 ≤ g^2*K*J by positivity]
  exact (abs_add_le _ _).trans ((add_le_add hFirst hSecond).trans
    ((by ring : N₁*RankOne.hOne t Y+N₂*RankOne.hOne t Y = (N₁+N₂)*RankOne.hOne t Y).le.trans
      (mul_le_mul_of_nonneg_right hNN (by exact Real.sqrt_nonneg _))))

end YauGap.Geometry
