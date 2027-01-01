module

public import Gap.Angular.ActualSingleSmoothBand
public import Gap.Angular.ActualSingleBandCurl
public import Gap.Angular.BorelLocalizedCurl

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- A physical curl localized by a smooth collar of any fixed inner
central region of the actual single-weight scale. Both the distribution
norm and the collar gradient are uniform in dimension and scale. -/
theorem actual_single_localized_central_curl {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s : ℝ} (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
      {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32),
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
      let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
      let S := centralBand (c/1536) (1536*C) s v t
      let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
        s*(∫ x in S,E x ∂weighted ρ)
      ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
        (∀ x, ‖x‖ = Real.sqrt n → x ∈ centralBand (c/768) (768*C) s v t → χ x = 1) ∧
        ∃ z : rankThreeSobolevSpace n t, ‖z‖ ≤ Real.sqrt (D*J) ∧
          ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,z⟫_ℝ =
            ∫ x,χ x*normalTensorSobolevPair ρ W A dW F.val x ∂round n := by
  have hC : 0 < C := hc.trans_le hcC
  let c' := c/1536
  let C' := 1536*C
  have hc' : 0 < c' := by positivity
  have hcc' : c' ≤ C' := by unfold c' C'; linarith only [hc,hcC]
  have hL : c' < 3*c/4096 := by unfold c'; linarith only [hc]
  have hR : 1152*C < C' := by unfold C'; linarith only [hC]
  have hOrd : c/768 ≤ 768*C := by linarith only [hc,hcC]
  obtain ⟨G,hG,hCut⟩ := exists_actual_single_smooth_band_cutoff (c := 3*c/4096) (C := 1152*C)
    (by positivity) (by linarith only [hc]) hOrd (by linarith only [hC])
  let g := Real.sqrt G
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨D,hD,hData⟩ := local_weak_curl_cost_of_traces hε hε₁ hb hM (Real.sqrt_nonneg G) hK
  refine ⟨D*(1+C'),by unfold C'; positivity,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu t ht ht₁ htU hsmall
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand c' C' s v t
  let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
    s*(∫ x in S,E x ∂weighted ρ)
  have hJ₃ : 0 ≤ ∫ x in S,E x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg hs.le hJ₃)
  have hN : 0 ≤ D*(1+C')*J := by positivity
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  obtain ⟨P,hP,hLoc⟩ := hData n hn₂ ρ A p h s hs u q y hq hXq hq₀ hu
  have hWP : P = weakNormalChargeTensor hn h hW := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hP,weakNormalChargeTensor_ae hn h hW] with x hx hy
    rw [hx,hy]
    change W x • tensorCoordinates (ρ x • complement A x) = tensorCoordinates ((ρ x*W x) • complement A x)
    rw [map_smul,map_smul,smul_smul,mul_comm (W x)]
  obtain ⟨χ₀,hχ₀,hχ₀B,hχ₀R⟩ := hCut hn p h hs hε hb.le hM u q hq hq₀ hu ht htU
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  have hv := (actual_spatial_moving_scale hn p h hs hε hb.le hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  obtain ⟨χ,ζ,hχ,hζ,hEq,hζB,hχS,hζS,hId,hGrad⟩ :=
    ambient_localization_of_round_band hv (mul_lt_mul_of_pos_right hL hs) (mul_lt_mul_of_pos_right hR hs)
      hχ₀ (fun x hx hOut ↦ by by_contra hnz; exact hOut ((hχ₀R x hx).2.1 hnz))
  obtain ⟨hS,hScalar,hTensor⟩ := actual_single_central_source_traces hn p h hs hε hb.le hM u q hq hq₀ hu
    ht ht₁ htU hc' hcc' hsmall
  let U := g/Real.sqrt t
  have hU : 0 ≤ U := by unfold U g; positivity
  have hU' : U*Real.sqrt t ≤ g := by unfold U; rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr ht)]
  have hχB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |χ x| ≤ 1 := by
    rw [hEq x hx,abs_of_nonneg (hχ₀B x).1]
    exact (hχ₀B x).2
  have hχG (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS χ x‖ ≤ U := by
    rw [gradS_congr_round hn hχ hχ₀ hEq hx]
    apply (sq_le_sq₀ (norm_nonneg _) hU).mp
    have hD₁ := (hχ₀R x hx).2.2
    have hD₂ : 0 ≤ |lapS χ₀ x| := abs_nonneg _
    have hD₃ : 0 ≤ ‖gradS χ₀ x‖^2 := sq_nonneg _
    rw [show U^2 = G/t by unfold U g; rw [div_pow,Real.sq_sqrt hG,Real.sq_sqrt ht.le]]
    linarith only [hD₁,hD₂,hD₃]
  have hPair (F : SmoothRankThreeFields n) :
      curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P =
        ∫ x,χ₀ x*normalTensorSobolevPair ρ W A dW F.val x ∂round n := by
    rw [← curlAgainstSmooth_congr_round hn (hχ₀.smul (smoothRankThree F))
      (hχ.smul (smoothRankThree F)) (fun x hx ↦ by change χ₀ x • F.val x = χ x • F.val x; rw [hEq x hx]) P,hWP]
    have hFχ := weakNormalCurl_pair hn h hW zero_lt_one le_rfl (rankThreeSmoothMul hχ₀ F)
    rw [real_inner_comm,roundWeakCurl_eq] at hFχ
    change curlAgainstSmooth hn (hχ₀.smul (smoothRankThree F)) (weakNormalChargeTensor hn h hW) =
      ∫ x,normalTensorSobolevPair ρ W A dW (fun y ↦ χ₀ y • F.val y) x ∂round n at hFχ
    simp_rw [normalTensorSobolevPair_scalar_test] at hFχ
    exact hFχ
  have hTan (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      |∫ x,χ₀ x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤
        Real.sqrt (D*(1+C')*J)*‖rankThreeSobolevJet n t F‖ := by
    have hSq := hLoc ht ht₁ hU hU' (show 0 ≤ C' by positivity) S hS hScalar hTensor hχ hζ hχB hχG
      (fun x _ ↦ by rw [abs_of_nonneg (hζB x).1]; exact (hζB x).2)
      hχS hζS hId (fun x _ ↦ hGrad x) F hFT
    rw [← hPair]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hN]
    exact hSq
  have hB₀ (x : Amb n) : ‖χ₀ x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hχ₀B x).1]; exact (hχ₀B x).2
  let L := weakNormalCurlWithWeightOnTests ρ W A dW χ₀ hn h hW hχ₀.continuous.aestronglyMeasurable (ae_of_all _ hB₀)
  obtain ⟨z,hz,hzPair⟩ := exists_hilbert_test_of_linear_bound (rankThreeSobolevJet n t) L
    (Real.sqrt_nonneg (D*(1+C')*J)) (fun F ↦ by
      let U := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
      have hP := weighted_normalCurl_tangent_test hn h hW hχ₀.continuous.aestronglyMeasurable (ae_of_all _ hB₀)
        (fun δ hδ ↦ ⟨χ₀,hχ₀,fun x ↦ by rw [← Real.norm_eq_abs]; exact hB₀ x,
          fun x _ ↦ by rw [sub_self,abs_zero]; exact hδ.le⟩) F
      change |∫ x,χ₀ x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤ _
      rw [hP]
      exact (hTan U (rankThreeTangentProject_tangent hn F.val)).trans
        (mul_le_mul_of_nonneg_left (tangentRankThree_project_jet_contraction hn ht.le F) (Real.sqrt_nonneg _)))
  exact ⟨χ₀,hχ₀,hχ₀B,fun x hx ↦ (hχ₀R x hx).1,z,hz,hzPair⟩

end YauGap.Geometry
