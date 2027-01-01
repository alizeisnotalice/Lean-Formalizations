module

public import Gap.Angular.ActualMovingDualBandApprox
public import Gap.Angular.ActualCommonCurlDistribution
public import Gap.Angular.WeightedCurlTangent

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- The published single-weight moving partition localizes the genuine
weak curl with its (W13) dual cost. The coefficient is independent of the
dimension, positive stress, common-test scale, and band index. -/
theorem actual_moving_partition_weak_curl_cost {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s : ℝ} (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0),
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
      let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → 2*t ≤ ε^2/32 →
      ∀ j : ℤ, (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 →
      let S := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v t
      let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
        s*(∫ x in S,E x ∂weighted ρ)
      ∀ F : SmoothRankThreeFields n,
        |∫ x,movingDualBandCutoff s (v t) j x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤
          Real.sqrt (D*(1+(2:ℝ)^j)*J)*‖rankThreeSobolevJet n t F‖ := by
  obtain ⟨B,hB,hDB⟩ := movingDualBandBump_uniform_derivative
  let g := 174*B/Real.log 2
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : 0 ≤ g := by unfold g; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨D,hD,hData⟩ := local_weak_curl_cost_of_traces hε hε₁ hb hM hg hK
  refine ⟨8*D,by positivity,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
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
    change W x • tensorCoordinates (ρ x • complement A x) =
      tensorCoordinates ((ρ x*W x) • complement A x)
    rw [map_smul,map_smul,smul_smul,mul_comm (W x)]
  have hEq (F : SmoothRankThreeFields n) :
      curlAgainstSmooth hn (smoothRankThree F) P =
        ∫ x,normalTensorSobolevPair ρ W A dW F.val x ∂round n := by
    rw [hWP,← roundWeakCurl_eq (ht := zero_lt_one) (ht₁ := le_rfl),real_inner_comm]
    exact weakNormalCurl_pair hn h hW zero_lt_one le_rfl F
  dsimp only
  intro t ht ht₁ htU j hsmall
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  let S := centralBand c C s v t
  let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
    s*(∫ x in S,E x ∂weighted ρ)
  let H := movingDualBandCutoff s (v t) j
  let N := Real.sqrt (8*D*(1+(2:ℝ)^j)*J)
  let G := g/Real.sqrt t
  have hG : 0 ≤ G := div_nonneg hg (Real.sqrt_nonneg _)
  have hG' : G*Real.sqrt t ≤ g := by unfold G; rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr ht)]
  have hC : C = 8*(2:ℝ)^j := by
    unfold C
    rw [zpow_add₀ (by norm_num),mul_comm]
    norm_num
  have hc : 0 < c := zpow_pos (by norm_num) _
  have hcC : c ≤ C := zpow_right_mono₀ (by norm_num) (by omega)
  have hC₀ := hc.le.trans hcC
  have hCi : (2:ℝ)^(j+2) < C := zpow_right_strictMono₀ (by norm_num) (by omega)
  have hci : c < (2:ℝ)^(j-2) := zpow_right_strictMono₀ (by norm_num) (by omega)
  obtain ⟨hS,hScalar,hTensor⟩ := actual_single_central_source_traces hn p h hs hε hb.le hM u q hq hq₀ hu
    ht ht₁ htU hc hcC hsmall
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv : Continuous (v t) := (actual_spatial_moving_scale hn p h hs hε hb.le hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hHm : AEStronglyMeasurable H (round n) :=
    ((movingDualBandBump_smooth j).continuous.measurable.comp
      (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)).aestronglyMeasurable
  have hHB : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1 := ae_of_all _ fun x ↦ by
    change ‖movingDualBandBump j _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (movingDualBandBump_bounds j _).1]
    exact (movingDualBandBump_bounds j _).2
  have hApprox (α : ℝ) (hα : 0 < α) :=
    actual_movingDualBandCutoff_approx hn p h hs hε hb.le hM u q hq hq₀ hu ht htU hB hDB j hα
  have hE : 0 ≤ ∫ x in S,E x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    refine ae_restrict_of_ae ?_
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg hs.le hE)
  have hD₀ : 0 ≤ 8*D*(1+(2:ℝ)^j)*J := by positivity
  have hCD : D*(1+C) ≤ 8*D*(1+(2:ℝ)^j) := by rw [hC]; nlinarith only [hD]
  have hTanBound (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      |∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤ N*‖rankThreeSobolevJet n t F‖ := by
    apply normalTensorSobolevPair_uniform_cutoff_bound h hW F hHm
    intro δ hδ
    obtain ⟨χ₀,hχ₀,hχ₀B,hχ₀A⟩ := hApprox δ hδ
    obtain ⟨χ,ζ,hχ,hζ,hSame,hζB,hχS,hζS,hId,hGrad⟩ :=
      ambient_localization_of_round_band hv (mul_lt_mul_of_pos_right hci hs) (mul_lt_mul_of_pos_right hCi hs)
        hχ₀ (fun x hx ↦ (hχ₀A x hx).2.1)
    have hχB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |χ x| ≤ 1 := by rw [hSame x hx]; exact hχ₀B x
    have hχG (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS χ x‖ ≤ G := by
      rw [gradS_congr_round hn hχ hχ₀ hSame hx]
      exact (hχ₀A x hx).2.2
    have hSq := hLoc ht ht₁ hG hG' hC₀ S hS hScalar hTensor hχ hζ hχB hχG
      (fun x _ ↦ by rw [abs_of_nonneg (hζB x).1]; exact (hζB x).2)
      hχS hζS hId (fun x _ ↦ hGrad x) F hFT
    have hBound := hSq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hJ) (sq_nonneg _))
    have hSameCurl := curlAgainstSmooth_congr_round hn (hχ₀.smul (smoothRankThree F))
      (hχ.smul (smoothRankThree F)) (fun x hx ↦ by change χ₀ x • F.val x = χ x • F.val x; rw [hSame x hx]) P
    have hFχ := hEq (rankThreeSmoothMul hχ₀ F)
    change curlAgainstSmooth hn (hχ₀.smul (smoothRankThree F)) P =
      ∫ x,normalTensorSobolevPair ρ W A dW (fun y ↦ χ₀ y • F.val y) x ∂round n at hFχ
    simp_rw [normalTensorSobolevPair_scalar_test] at hFχ
    refine ⟨χ₀,hχ₀,hχ₀B,(fun x hx ↦ (hχ₀A x hx).1),?_⟩
    rw [← hFχ,hSameCurl]
    apply (sq_le_sq₀ (abs_nonneg _) (by unfold N; positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hD₀]
    exact hBound
  intro F
  let U := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  have hProj := weighted_normalCurl_tangent_test hn h hW hHm hHB
    (fun δ hδ ↦ by
      obtain ⟨χ,hχ,hχB,hA⟩ := hApprox δ hδ
      exact ⟨χ,hχ,hχB,fun x hx ↦ (hA x hx).1⟩) F
  change (∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n) =
    ∫ x,H x*normalTensorSobolevPair ρ W A dW U.val x ∂round n at hProj
  change |∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤ N*‖rankThreeSobolevJet n t F‖
  rw [hProj]
  exact (hTanBound U (rankThreeTangentProject_tangent hn F.val)).trans
    (mul_le_mul_of_nonneg_left (tangentRankThree_project_jet_contraction hn ht.le F) (Real.sqrt_nonneg _))

end YauGap.Geometry
