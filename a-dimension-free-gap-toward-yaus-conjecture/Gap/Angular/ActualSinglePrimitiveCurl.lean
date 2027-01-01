module

public import Gap.Angular.SingleCurlProduct
public import Gap.Angular.SinglePrimitiveGlobalMultiplier
public import Gap.Angular.ActualSingleLocalizedCentralCurl
public import Gap.Angular.ActualCentralWeight
public import Gap.Angular.PrimitiveLocalizedCurl

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

private theorem norm_le_of_dense_inner_bound {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : X → E} (hJ : DenseRange j) (v : E) {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ x, |⟪v,j x⟫_ℝ| ≤ N*‖j x‖) : ‖v‖ ≤ N := by
  have hC : IsClosed {y : E | |⟪v,y⟫_ℝ| ≤ N*‖y‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hR : range j ⊆ {y : E | |⟪v,y⟫_ℝ| ≤ N*‖y‖} := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have hV : |⟪v,v⟫_ℝ| ≤ N*‖v‖ := closure_minimal hR hC (hJ v)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hV
  by_cases hp : 0 < ‖v‖
  · exact le_of_mul_le_mul_right hV hp
  · exact (le_of_not_gt hp).trans hN

/-- The actual positive single-weight central factor gives the physical
(W:13) curl cost, including the separate intrinsic derivative cost from
its product with the original Bellman quartic. -/
theorem actual_single_primitive_curl_dual {ε b M c C : ℝ}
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
      let V x := scalePrimitive v t x/s
      let H x := actualCentralProfile c C (V x)
      let dH x := deriv (actualCentralProfile c C) (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
      let I := ∫ x in S,W x*⟪A x (dH x),dH x⟫_ℝ ∂weighted ρ
      ∃ hG : VolumeHOne (W*H) (fun x ↦ H x • dW x+W x • dH x),
        ‖roundWeakCurl hn (weakNormalChargeTensor hn h hG) ht ht₁‖^2 ≤ D*(J+s*I) := by
  obtain ⟨D,hD,hLoc⟩ := actual_single_localized_central_curl hε hε₁ hb hM hc hcC
  obtain ⟨L,hL,hMul⟩ := actual_single_primitive_cutoff_global_multiplier hc hcC
  let C' := 1536*C
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)*C'
  have hC : 0 < C := hc.trans_le hcC
  have hK : 0 ≤ K := by unfold K C'; positivity
  refine ⟨2*(D*(6+4*L)+4*K),by positivity,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu t ht ht₁ htU hsmall
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand (c/1536) C' s v t
  let S₀ := centralBand (c/768) (768*C) s v t
  let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
    s*(∫ x in S,E x ∂weighted ρ)
  let f := actualCentralProfile c C
  let V x := scalePrimitive v t x/s
  let V' x := s⁻¹ • scalePrimitiveGradient v t x
  let H x := f (V x)
  let dH x := deriv f (V x) • V' x
  let I := ∫ x in S,W x*⟪A x (dH x),dH x⟫_ℝ ∂weighted ρ
  have hf : ContDiff ℝ ∞ f := movingCentralProfile_smooth _ _ _ _
  have ha : c/192 < c/96 := by linarith only [hc]
  have hb' : 4*C < 8*C := by linarith only [hC]
  have hfB (r : ℝ) : f r ∈ Icc 0 1 := movingCentralProfile_bounds _ _ _ _ _
  have hfA (r : ℝ) : |f r| ≤ 1 := by rw [abs_of_nonneg (hfB r).1]; exact (hfB r).2
  have hfC : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := c/192) (b := 8*C))
    intro r hr
    by_cases h₁ : r ≤ c/192
    · exact movingCentralProfile_zero ha hb' (Or.inl h₁)
    · exact movingCentralProfile_zero ha hb' (Or.inr (le_of_not_ge fun h₂ ↦ hr ⟨(lt_of_not_ge h₁).le,h₂⟩))
  have hsmall₀ : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
    have hExp := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1920000)
    have hP := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (768*C)*(2^52:ℝ)*t^48 by positivity)
    nlinarith only [hP,hsmall,show 0 ≤ (768*C)*(2^52:ℝ)*t^48 by positivity]
  have hSupport (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hOut : x ∉ S₀) : H x = 0 ∧ dH x = 0 := by
    have hZ : H x = 0 := le_antisymm (le_of_not_gt fun hp ↦ hOut
        ((actual_central_profile_band hn p h hs hε hb.le hM u q hq hq₀ hu ht htU hc hcC hsmall₀ hx).2 hp)) (hfB _).1
    have hMin : IsLocalMin f (V x) := Eventually.of_forall (fun r ↦ by change H x ≤ f r; rw [hZ]; exact (hfB r).1)
    exact ⟨hZ,by unfold dH; rw [hMin.deriv_eq_zero,zero_smul]⟩
  have hSS : S₀ ⊆ S := fun x hx ↦ ⟨(mul_le_mul_of_nonneg_right (by linarith only [hc]) hs.le).trans hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right (by unfold C'; linarith only [hC]) hs.le)⟩
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  obtain ⟨hH,hG⟩ := actual_central_weight_HOne hn p h hs hε hb.le hM u q hq hq₀ hu ht htU hf hfC
  change VolumeHOne H dH at hH
  change VolumeHOne (W*H) (fun x ↦ H x • dW x+W x • dH x) at hG
  have hHB : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1 := ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hfA _
  have hWm := hW.1.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul p.weighted_le)
  have hWB : ∀ᵐ x ∂weighted ρ, 0 ≤ W x ∧ W x ≤ M^4 := huB.mono fun x hx ↦ by
    refine ⟨obstacleWeight_nonneg _ _ _,pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ hM) _⟩
    linarith only [hx,hb]
  obtain ⟨χ,hχ,hχB,hχI,z,hz,hzPair⟩ := hLoc hn hn₂ p h hs u q y hq hXq hq₀ hu ht ht₁ htU hsmall
  have hχM : AEStronglyMeasurable χ (round n) := hχ.continuous.aestronglyMeasurable
  have hχA : ∀ᵐ x ∂round n, ‖χ x‖ ≤ 1 := ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hχB x).1]; exact (hχB x).2
  have hχH : ∀ᵐ x ∂round n, χ x*H x = H x := by
    filter_upwards [round_support n] with x hx
    by_cases hS₀ : x ∈ S₀
    · rw [hχI x hx hS₀,one_mul]
    · rw [(hSupport x hx hS₀).1,mul_zero]
  have hApprox (δ : ℝ) (hδ : 0 < δ) := exists_uniform_round_jet_comp_approx
    (fun _ hδ' ↦ actual_normalized_primitive_uniform_jet_approx hn p h hs hε hb.le hM u q hq hq₀ hu ht htU hδ') hf hfC hfA hδ
  obtain ⟨hS,_,hTr⟩ := actual_single_central_source_traces hn p h hs hε hb.le hM u q hq hq₀ hu ht ht₁ htU
    (show 0 < c/1536 by positivity) (show c/1536 ≤ C' by unfold C'; linarith only [hc,hcC]) hsmall
  have hI : 0 ≤ I := by
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [hWB,h.2.2.1.2.1] with x hWx hx
    exact mul_nonneg hWx.1 ((h.2.2.2 x hx).2.1.2.2.1 _)
  have hJ₃ : 0 ≤ ∫ x in S,E x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg hs.le hJ₃)
  let X := roundWeakCurl hn (weakNormalChargeTensor hn h hG) ht ht₁
  let N := Real.sqrt (D*J)*Real.sqrt (6+4*L)+2*Real.sqrt I*Real.sqrt (K*s)
  have hN : 0 ≤ N := by unfold N; positivity
  have hTan (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      |⟪X,rankThreeSobolevJet n t F⟫_ℝ| ≤ N*‖rankThreeSobolevJet n t F‖ := by
    have hB := weak_normal_curl_cutoff_from_gradient_multiplier hn h ht ht₁ hL hW hχM hχA hχH hH.2.1
      hApprox z hzPair F hFT (hMul hn p h hs hε hb.le hM u q hq hq₀ hu ht ht₁ htU hsmall F hFT)
    have hTrace := hTr F hFT
    change (∫ x in S,W x*‖F.val x‖^2 ∂weighted ρ) ≤ K*s*‖rankThreeSobolevJet n t F‖^2 at hTrace
    have hR := Real.sqrt_le_sqrt hTrace
    rw [Real.sqrt_mul (mul_nonneg hK hs.le),Real.sqrt_sq (norm_nonneg _)] at hR
    have hWedge := (actual_central_cutoff_wedge_cost hn p h hH (pow_nonneg hM 4) hWm hWB
      (smoothRankThree F).continuous S).2
    have hEq : (∫ x,W x*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ) =
        ∫ x in S,W x*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [h.2.2.1.2.1] with x hx
      by_cases hS' : x ∈ S
      · rw [Set.indicator_of_mem hS']
      · rw [Set.indicator_of_notMem hS']
        change W x*⟪wedgeTensorFirstLinear (complement A x) (dH x),F.val x⟫_ℝ = 0
        rw [(hSupport x hx (fun hm ↦ hS' (hSS hm))).2,map_zero,inner_zero_left,mul_zero]
    change |⟪roundWeakCurl hn (weakNormalChargeTensor hn h hG) ht ht₁,rankThreeSobolevJet n t F⟫_ℝ| ≤ _
    rw [weakNormalCurl_pair,normalCurl_single_product h hW hH hG hHB F,hEq]
    have hUpper₁ := hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)) (norm_nonneg _))
    have hUpper₂ : |∫ x in S,W x*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ| ≤
        (2*Real.sqrt I)*(Real.sqrt (K*s)*‖rankThreeSobolevJet n t F‖) :=
      hWedge.trans (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2*Real.sqrt I))
    exact (abs_add_le _ _).trans ((add_le_add hUpper₁ hUpper₂).trans_eq (by unfold N; ring))
  have hXN : ‖X‖ ≤ N := by
    refine norm_le_of_dense_inner_bound (rankThreeSobolevJet_dense n t) X hN (fun F ↦ ?_)
    let U := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
    have hP : ⟪X,rankThreeSobolevJet n t F⟫_ℝ = ⟪X,rankThreeSobolevJet n t U⟫_ℝ := by
      rw [← real_inner_comm X (rankThreeSobolevJet n t F),← real_inner_comm X (rankThreeSobolevJet n t U)]
      simp only [X,roundWeakCurl_eq]
      exact (weakCurl_tangent_test hn (smoothRankThree F) (weakNormalChargeTensor hn h hG)).symm
    rw [hP]
    exact (hTan U (rankThreeTangentProject_tangent hn F.val)).trans
      (mul_le_mul_of_nonneg_left (tangentRankThree_project_jet_contraction hn ht.le F) hN)
  have hN₂ : N^2 ≤ 2*(D*(6+4*L)+4*K)*(J+s*I) := by
    let p₁ := Real.sqrt (D*J)*Real.sqrt (6+4*L)
    let p₂ := 2*Real.sqrt I*Real.sqrt (K*s)
    have he₁ : p₁^2 = D*J*(6+4*L) := by unfold p₁; rw [mul_pow,Real.sq_sqrt (mul_nonneg hD hJ),Real.sq_sqrt (by positivity)]
    have he₂ : p₂^2 = 4*I*(K*s) := by unfold p₂; rw [mul_pow,mul_pow,Real.sq_sqrt hI,Real.sq_sqrt (mul_nonneg hK hs.le)]; norm_num
    change (p₁+p₂)^2 ≤ _
    calc
      _ ≤ 2*(p₁^2+p₂^2) := by nlinarith only [sq_nonneg (p₁-p₂)]
      _ = 2*(D*(6+4*L)*J+4*K*(s*I)) := by rw [he₁,he₂]; ring
      _ ≤ _ := by nlinarith only [show 0 ≤ 4*K*J by positivity,show 0 ≤ D*(6+4*L)*(s*I) by positivity]
  exact ⟨hG,(pow_le_pow_left₀ (norm_nonneg _) hXN 2).trans hN₂⟩

end YauGap.Geometry
