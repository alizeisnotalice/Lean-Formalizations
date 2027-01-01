module

public import Gap.Angular.ActualCommonMovingDualBandApprox

public import Gap.Angular.ActualCommonScaleCurlCost
public import Gap.Angular.WeightedCurlTangent

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- Undifferentiated true common curl on every logarithmic dyadic band,
with a coefficient uniform over dyadic labels and chosen before the positive weights. -/
theorem actual_common_dyadic_component_curl_uniform
    {ε b M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {i : ι} (hi : i ∈ Q.indices),
      Q.c i ≤ 1 →
      let O := Q.component i
      O.ε = ε → O.b = b → O.M = M →
      weightedH2Value p O.q ≠ 0 →
      (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ O.M) →
      ∀ y : RoundDomain n, ∀ {t : ℝ}, 0 < t → t ≤ 1 → 2*t ≤ Q.U →
      ∀ j : ℤ, (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 →
      let c := (2:ℝ)^(j-3)
      let C := (2:ℝ)^(j+3)
      let S := centralBand c C s Q.scale t
      let J := (∫ x in S,hsSq (componentCorrected O y x) ∂round n)+
        s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,componentCurlEnergy O x ∂weighted ρ)
      ∀ F : SmoothRankThreeFields n,
        |∫ x,movingDualBandCutoff s (Q.scale t) j x*normalTensorSobolevPair ρ O.weight A
          (obstacleWeightedGrad O.b p O.u) F.val x ∂round n| ≤
          Real.sqrt (D*(1+C)/Q.c i*J)*‖rankThreeSobolevJet n t F‖ := by
  obtain ⟨D₀,hD₀,hBump⟩ := movingDualBandBump_uniform_derivative
  let g := 174*D₀/Real.log 2
  let K := Components.traceConstant 1
  have hg : 0 ≤ g := div_nonneg (mul_nonneg (by norm_num) hD₀) (Real.log_pos (by norm_num)).le
  have hK : 0 ≤ K := Components.traceConstant_nonneg (by norm_num)
  obtain ⟨D,hD,hData⟩ := local_weak_curl_cost_of_traces hε hε₁ hb hM hg hK
  refine ⟨D,hD,?_⟩
  intro n hn hn₂ ρ A p h s ι Q hs i hi hc₁
  let O := Q.component i
  change O.ε = ε → O.b = b → O.M = M →
    weightedH2Value p O.q ≠ 0 →
    (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ O.M) → _
  intro hOε hOb hOM hq₀ hXq y t ht ht₁ htU j hSmall
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  let c' := (2:ℝ)^(j-2)
  let C' := (2:ℝ)^(j+2)
  have hc' : c < c' := zpow_right_strictMono₀ (by norm_num) (by omega)
  have hC'' : C' < C := zpow_right_strictMono₀ (by norm_num) (by omega)
  have hC₀ : 0 ≤ C := zpow_nonneg (by norm_num) _
  let R : Transport.Range Q c C t :=
    ⟨hs,zpow_pos (by norm_num) _,zpow_right_mono₀ (by norm_num) (by omega),ht,htU,hSmall⟩
  have htI : t ∈ Ioc 0 t := ⟨ht,le_rfl⟩
  let S := centralBand c C s Q.scale t
  let J := (∫ x in S,hsSq (componentCorrected O y x) ∂round n)+
    s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,componentCurlEnergy O x ∂weighted ρ)
  let H := movingDualBandCutoff s (Q.scale t) j
  let dW := obstacleWeightedGrad O.b p O.u
  have hc₀ := Q.positive i hi
  have hq : ∀ᵐ x ∂weighted ρ, |weightedH2Value p O.q x| ≤ M := by rw [← hOM]; exact O.source_bound
  have hXq' : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ M := by rw [← hOM]; exact hXq
  have hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε O.u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) O.q) z)
      (obstacleZ p h s ε O.u z - obstacleZ p h s ε O.q z) = 0 := by rw [← hOε]; exact O.obstacle_eq
  obtain ⟨P,hP,hL⟩ := hData n hn₂ ρ A p h s R.hs O.u O.q y hq hXq' hq₀ hu
  have hW := common_component_HOne O R.hs
  have hWP : P = weakNormalChargeTensor hn h hW := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hP,weakNormalChargeTensor_ae hn h hW] with x hx hy
    rw [hx,hy]
    change obstacleWeight b (weightedH2Value p O.u) x • tensorCoordinates (ρ x • complement A x) =
      tensorCoordinates ((ρ x*O.weight x) • complement A x)
    rw [← hOb,map_smul,map_smul,smul_smul]
    change (O.weight x*ρ x) • tensorCoordinates (complement A x) =
      (ρ x*O.weight x) • tensorCoordinates (complement A x)
    rw [mul_comm (O.weight x)]
  have hEq (F : SmoothRankThreeFields n) :
      curlAgainstSmooth hn (smoothRankThree F) P =
        ∫ x,normalTensorSobolevPair ρ O.weight A dW F.val x ∂round n := by
    rw [hWP,← roundWeakCurl_eq (ht := zero_lt_one) (ht₁ := le_rfl),real_inner_comm]
    exact weakNormalCurl_pair hn h hW zero_lt_one le_rfl F
  have htU₁ : t ≤ Q.U := by linarith only [ht,htU]
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv := (Q.spatial hs ht htU₁
    (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hHm : AEStronglyMeasurable H (round n) :=
    ((movingDualBandBump_smooth j).continuous.measurable.comp
      (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)).aestronglyMeasurable
  have hHB : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1 := ae_of_all _ fun x ↦ by
    have he := movingDualBandBump_bounds j ((Real.log (Q.scale t x)-Real.log s)/Real.log 2)
    change |movingDualBandBump j ((Real.log (Q.scale t x)-Real.log s)/Real.log 2)| ≤ 1
    rw [abs_of_nonneg he.1]
    exact he.2
  have hApprox (δ : ℝ) (hδ : 0 < δ) :=
    actual_common_movingDualBandCutoff_approx Q hs ht htU hD₀ hBump j hδ
  have hEg : 0 ≤ ∫ x in S,componentCurlEnergy O x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    refine ae_restrict_of_ae ?_
    filter_upwards [obstacleRelativeEnergy_nonneg p h O.u O.b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg R.hs.le hEg)
  have hD' : 0 ≤ D*(1+C)/Q.c i*J := by positivity
  let N := Real.sqrt (D*(1+C)/Q.c i*J)
  let G₀ := g/Real.sqrt t
  have hG₀ : 0 ≤ G₀ := div_nonneg hg (Real.sqrt_nonneg _)
  have hG₁ : G₀*Real.sqrt t ≤ g := by unfold G₀; rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr ht)]
  obtain ⟨hS₀,hT₀⟩ := common_component_traces R htI ht₁ hi
  have hScalar {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) (hηS : ∀ x ∉ S, η x = 0) :
      (∫ x,obstacleWeight b (weightedH2Value p O.u) x*η x^2 ∂weighted ρ) ≤
        K*(C/Q.c i)*s*scalarFirstEnergy t η := by
    have ht' := hS₀ hη hηS
    change (∫ x,O.weight x*η x^2 ∂weighted ρ) ≤ K/Q.c i*C*s*scalarFirstEnergy t η at ht'
    rw [← hOb]
    exact ht'.trans_eq (by ring)
  have hTensor (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      (∫ x in S,obstacleWeight b (weightedH2Value p O.u) x*‖F.val x‖^2 ∂weighted ρ) ≤
        K*(C/Q.c i)*s*‖rankThreeSobolevJet n t F‖^2 := by
    have ht' := hT₀ F hFT
    change (∫ x in S,O.weight x*‖F.val x‖^2 ∂weighted ρ) ≤ K/Q.c i*C*s*‖rankThreeSobolevJet n t F‖^2 at ht'
    rw [← hOb]
    exact ht'.trans_eq (by ring)
  have hRatio : 1+C/Q.c i ≤ (1+C)/Q.c i := by
    apply (le_div_iff₀ hc₀).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ hc₀.ne']
    exact add_le_add_left hc₁ C
  have hTanBound (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      |∫ x,H x*normalTensorSobolevPair ρ O.weight A dW F.val x ∂round n| ≤ N*‖rankThreeSobolevJet n t F‖ := by
    apply normalTensorSobolevPair_uniform_cutoff_bound h hW F hHm
    intro δ hδ
    obtain ⟨χ₀,hχ₀,hχ₀B,hAround⟩ := hApprox δ hδ
    obtain ⟨χ,ζ,hχ,hζ,hSame,hζB,hχS,hζS,hId,hGrad⟩ :=
      ambient_localization_of_round_band hv (mul_lt_mul_of_pos_right hc' R.hs) (mul_lt_mul_of_pos_right hC'' R.hs)
        hχ₀ (fun x hx ↦ (hAround x hx).2.1)
    have hχB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |χ x| ≤ 1 := by rw [hSame x hx]; exact hχ₀B x
    have hχG (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS χ x‖ ≤ G₀ := by
      rw [gradS_congr_round hn hχ hχ₀ hSame hx]
      exact (hAround x hx).2.2
    have hSq := hL ht ht₁ hG₀ hG₁ (div_nonneg hC₀ hc₀.le) S (Transport.band_measurable Q R.hs.le c C t)
      hScalar hTensor hχ hζ hχB hχG (fun x _ ↦ by rw [abs_of_nonneg (hζB x).1]; exact (hζB x).2)
        hχS hζS hId (fun x _ ↦ hGrad x) F hFT
    change (curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P)^2 ≤ D*(1+C/Q.c i)*
      ((∫ x in S,hsSq (componentCorrected O y x) ∂round n)+
        s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,
          obstacleRelativeEnergy b p A O.u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient O.q x),roundH2Gradient O.q x⟫_ℝ ∂weighted ρ))*
        ‖rankThreeSobolevJet n t F‖^2 at hSq
    rw [← hOb,← hOM] at hSq
    have hBound : (curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P)^2 ≤
        D*(1+C)/Q.c i*J*‖rankThreeSobolevJet n t F‖^2 := hSq.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hD)
        hJ) (sq_nonneg _)).trans_eq (by ring))
    have hSameCurl := curlAgainstSmooth_congr_round hn (hχ₀.smul (smoothRankThree F))
      (hχ.smul (smoothRankThree F)) (fun x hx ↦ by change χ₀ x • F.val x = χ x • F.val x; rw [hSame x hx]) P
    have hFχ := hEq (rankThreeSmoothMul hχ₀ F)
    change curlAgainstSmooth hn (hχ₀.smul (smoothRankThree F)) P =
      ∫ x,normalTensorSobolevPair ρ O.weight A dW (fun y ↦ χ₀ y • F.val y) x ∂round n at hFχ
    simp_rw [normalTensorSobolevPair_scalar_test] at hFχ
    refine ⟨χ₀,hχ₀,hχ₀B,(fun x hx ↦ (hAround x hx).1),?_⟩
    rw [← hFχ,hSameCurl]
    apply (sq_le_sq₀ (abs_nonneg _) (by unfold N; positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hD']
    exact hBound
  dsimp only
  intro F
  let U := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  have hProj := weighted_normalCurl_tangent_test hn h hW hHm hHB
    (fun δ hδ ↦ by
      obtain ⟨χ,hχ,hχB,hA⟩ := hApprox δ hδ
      exact ⟨χ,hχ,hχB,fun x hx ↦ (hA x hx).1⟩) F
  change (∫ x,H x*normalTensorSobolevPair ρ O.weight A dW F.val x ∂round n) =
    ∫ x,H x*normalTensorSobolevPair ρ O.weight A dW U.val x ∂round n at hProj
  change |∫ x,H x*normalTensorSobolevPair ρ O.weight A dW F.val x ∂round n| ≤ N*‖rankThreeSobolevJet n t F‖
  rw [hProj]
  exact (hTanBound U (rankThreeTangentProject_tangent hn F.val)).trans
    (mul_le_mul_of_nonneg_left (tangentRankThree_project_jet_contraction hn ht.le F) (Real.sqrt_nonneg _))

end YauGap.Geometry
