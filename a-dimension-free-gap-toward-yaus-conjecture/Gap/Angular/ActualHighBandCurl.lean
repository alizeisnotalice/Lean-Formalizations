module

public import Gap.Angular.ActualHighCutoffJet
public import Gap.Angular.CutoffTransitionCost
public import Gap.Angular.SingleCurlProduct
public import Gap.Angular.WeightedCurlMultiplier
public import Gap.Angular.ActualSingleBandCurl

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology NNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- The actual high cutoff in (W16), on a genuine dyadic band. The squared
curl cost adds the specified `2^j s/t` multiple of the mass of the physical
transition. The original three local energies stay unchanged. -/
theorem actual_high_band_curl_dual {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s : ℝ} (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
      {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32)
      (j : ℤ), (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
      let χ := movingDualBandCutoff s v j
      let H x := 1-sharpHighMovingCutoff s t v x
      let dH x := -gradS (sharpHighMovingCutoff s t v) x
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
      let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
      let S := v ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)
      let B := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
      let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
        s*(∫ x in S,E x ∂weighted ρ)
      let I := (2:ℝ)^j*s/t*(∫ x in S∩B,W x ∂weighted ρ)
      VolumeHOne (W*H) (fun x ↦ H x • dW x+W x • dH x) ∧
        ∀ F : SmoothRankThreeFields n,
          |∫ x,χ x*normalTensorSobolevPair ρ (W*H) A (fun z ↦ H z • dW z+W z • dH z) F.val x ∂round n|^2 ≤
            D*((1+(2:ℝ)^j)*J+I)*‖rankThreeSobolevJet n t F‖^2 := by
  obtain ⟨D,hD,hBand⟩ := actual_moving_partition_weak_curl_cost hε hε₁ hb hM
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  obtain ⟨D₁,hD₁,hDB⟩ := movingDualBandBump_uniform_derivative
  let g := 68*(L:ℝ)/Real.log 2
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(192*Real.exp 1935000)
  have hg : 0 ≤ g := by unfold g; exact div_nonneg (mul_nonneg (by norm_num) L.coe_nonneg) (Real.log_pos (by norm_num)).le
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨2*((2+g)^2*D+4*g^2*K),by positivity,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu t ht ht₁ htU j hsmall
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
  let χ := movingDualBandCutoff s v j
  let H x := 1-sharpHighMovingCutoff s t v x
  let dH x := -gradS (sharpHighMovingCutoff s t v) x
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let dG x := H x • dW x+W x • dH x
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  let S := v ⁻¹' Icc (c*s) (C*s)
  let B := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
  let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
    s*(∫ x in S,E x ∂weighted ρ)
  let I := (2:ℝ)^j*s/t*(∫ x in S∩B,W x ∂weighted ρ)
  let e := (g^2/t)*(∫ x in S∩B,W x ∂weighted ρ)
  obtain ⟨hH,hApprox,hGH,hSH⟩ := actual_single_high_cutoff_jet hn p h hs hε hb.le hM u q hq hq₀ hu ht htU hL
  change VolumeHOne H dH at hH
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  have hWB : ∀ᵐ x ∂weighted ρ, 0 ≤ W x ∧ W x ≤ M^4 := huB.mono fun x hx ↦ by
    refine ⟨obstacleWeight_nonneg _ _ _,pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ hM) _⟩
    linarith only [hx,hb]
  have hWm := hW.1.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul p.weighted_le)
  have hWBμ : ∀ᵐ x ∂round n, 0 ≤ W x ∧ W x ≤ M^4 :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted) hWB
  have hHB (x : Amb n) : |H x| ≤ 1 := by
    have hH₀ := sharpHighScalarCutoff_mem_Icc (s/t^18) (v x)
    change |1-sharpHighScalarCutoff (s/t^18) (v x)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hH₀.2)]
    exact sub_le_self _ hH₀.1
  have hHBμ : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1 := ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hHB x
  have hG : VolumeHOne (W*H) dG := volumeHOne_mul_bounded hW hH (pow_nonneg hM 4) zero_le_one
    (hWBμ.mono fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) (ae_of_all _ hHB)
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv := (actual_spatial_moving_scale hn p h hs hε hb.le hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hz)).2.2.1.continuous
  have hB : MeasurableSet B := isClosed_Icc.measurableSet.preimage hv.measurable
  have hχm : Measurable χ := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)
  have hχB (x : Amb n) : χ x ∈ Icc 0 1 := movingDualBandBump_bounds j _
  have hχBμ : ∀ᵐ x ∂round n, ‖χ x‖ ≤ 1 := ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hχB x).1]; exact (hχB x).2
  have hOut (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hxS : x ∉ S) : χ x = 0 := by
    by_contra hxχ
    have hv₀ := (actual_moving_log_scale hn p h hs hε hb.le hM u q hq hq₀ hu ht htU hx).1
    obtain ⟨hL,hR⟩ := movingDualBandCutoff_support hs j hv₀ hxχ
    apply hxS
    exact ⟨(mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j-1)) hs.le).trans hL,
      hR.trans (mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j+1 ≤ j+3)) hs.le)⟩
  obtain ⟨hS,_,hTr⟩ := actual_single_central_source_traces hn p h hs hε hb.le hM u q hq hq₀ hu ht ht₁ htU
    (zpow_pos (by norm_num) (j-3)) (zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j+3)) hsmall
  change MeasurableSet S at hS
  have hC : C = 8*(2:ℝ)^j := by unfold C; rw [zpow_add₀ (by norm_num),mul_comm]; norm_num
  have hMass : 0 ≤ ∫ x in S∩B,W x ∂weighted ρ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hWB.mono fun _ hx ↦ hx.1))
  have hI : 0 ≤ I := by unfold I; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hJ₃ : 0 ≤ ∫ x in S,E x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg hs.le hJ₃)
  let N₁ := (2+g)*Real.sqrt (D*(1+(2:ℝ)^j)*J)
  let N₂ := 2*Real.sqrt e*Real.sqrt (K*(2:ℝ)^j*s)
  have hN : 0 ≤ N₁+N₂ := by unfold N₁ N₂; positivity
  have hTan (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      |∫ x,χ x*normalTensorSobolevPair ρ (W*H) A dG F.val x ∂round n| ≤
        (N₁+N₂)*‖rankThreeSobolevJet n t F‖ := by
    have hOriginal := weak_weighted_normal_curl_lipschitz_multiplier hn h ht ht₁ (Real.sqrt_nonneg _) hg hW
      hχm.aestronglyMeasurable hχBμ hGH hApprox (hBand hn hn₂ p h hs u q y hq hXq hq₀ hu ht ht₁ htU j hsmall) F
    change |∫ x,H x*(χ x*normalTensorSobolevPair ρ W A dW F.val x) ∂round n| ≤
      N₁*‖rankThreeSobolevJet n t F‖ at hOriginal
    have hTest := hTr F hFT
    have hR : Real.sqrt (∫ x in S,W x*‖F.val x‖^2 ∂weighted ρ) ≤ Real.sqrt (K*(2:ℝ)^j*s)*‖rankThreeSobolevJet n t F‖ := by
      have hE : K*(2:ℝ)^j*s = (2+4/(1-(2:ℝ)^(-1/8:ℝ))^2)*(24*Real.exp 1935000)*C*s := by rw [hC]; unfold K; ring
      have hp := Real.sqrt_le_sqrt hTest
      change Real.sqrt (∫ x in S,W x*‖F.val x‖^2 ∂weighted ρ) ≤ _ at hp
      rw [← hE,Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)] at hp
      exact hp
    have hDeriv := (cutoff_transition_source_cost hn p h (S := S) hH (pow_nonneg hM 4) hg ht hWm hWB hχm.aestronglyMeasurable
      (ae_of_all _ hχB) hB ((h.2.2.1.2.1).mono hGH) ((h.2.2.1.2.1).mono hSH) (smoothRankThree F).continuous
      (continuous_const (y := (0:Amb n)))).1
    change |∫ x in S,(W x*χ x)*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ| ≤
      2*Real.sqrt e*Real.sqrt (∫ x in S,W x*‖F.val x‖^2 ∂weighted ρ) at hDeriv
    have hEq : (∫ x,(W x*χ x)*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ) =
        ∫ x in S,(W x*χ x)*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [h.2.2.1.2.1] with x hx
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
      · rw [Set.indicator_of_notMem hxS,hOut x hx hxS,mul_zero,zero_mul]
    rw [normalCurl_single_weighted_product h hW hH hG hHBμ hχm.aestronglyMeasurable hχBμ F,hEq]
    have hD' := hDeriv.trans (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2*Real.sqrt e))
    exact (abs_add_le _ _).trans ((add_le_add hOriginal hD').trans_eq (by unfold N₂; ring))
  refine ⟨hG,?_⟩
  intro F
  let U := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  have hProj := weighted_normalCurl_tangent_test hn h hG hχm.aestronglyMeasurable hχBμ
    (fun δ hδ ↦ by
      obtain ⟨a,ha,haB,haE⟩ := actual_movingDualBandCutoff_approx hn p h hs hε hb.le hM u q hq hq₀ hu ht htU hD₁ hDB j hδ
      exact ⟨a,ha,haB,fun x hx ↦ (haE x hx).1⟩) F
  have hP : |∫ x,χ x*normalTensorSobolevPair ρ (W*H) A dG F.val x ∂round n| ≤
      (N₁+N₂)*‖rankThreeSobolevJet n t F‖ := by
    rw [hProj]
    exact (hTan U (rankThreeTangentProject_tangent hn F.val)).trans
      (mul_le_mul_of_nonneg_left (tangentRankThree_project_jet_contraction hn ht.le F) hN)
  have he₁ : N₁^2 = (2+g)^2*D*((1+(2:ℝ)^j)*J) := by unfold N₁; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have he₂ : N₂^2 = 4*g^2*K*I := by
    unfold N₂
    rw [mul_pow,mul_pow,Real.sq_sqrt he,Real.sq_sqrt (by positivity)]
    unfold e I
    ring
  have hNN : (N₁+N₂)^2 ≤ 2*((2+g)^2*D+4*g^2*K)*((1+(2:ℝ)^j)*J+I) := by
    calc
      _ ≤ 2*(N₁^2+N₂^2) := by nlinarith only [sq_nonneg (N₁-N₂)]
      _ ≤ _ := by rw [he₁,he₂]; nlinarith only [show 0 ≤ (2+g)^2*D*I by positivity,
        show 0 ≤ 4*g^2*K*((1+(2:ℝ)^j)*J) by positivity]
  exact (pow_le_pow_left₀ (abs_nonneg _) hP 2).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hNN (sq_nonneg _))

end YauGap.Geometry
