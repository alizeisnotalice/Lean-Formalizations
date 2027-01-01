module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryCurl
public import Gap.Recovery.Section10.ActualPhaseSquaredCurl

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

/-- Original P26 leading nonoscillatory weak charge costs: the
normal defect, current and normal curl each use the genuinely selected
physical predecessor and Fisher density. -/
theorem nonosc_actual_dual_row (hj:j∈Finset.Icc 2 J)(hK:0<K)(i:ℕ)(hi:i∈P.indices)
    (BN:Transport.Range (P.Q i) (1/8) 16 T){t b:ℝ}(ht:t∈Ioc 0 T)(hb:b∈Ioc 0 1)(hsmall:b*t≤1)
    {N Q:ℝ}(hN:0≤N)(hQ:0≤Q)
    (hξ:VolumeHOne (nonoscRatio (P:=P) i t) (S.nonoscRatioGradient i t))
    (hξB:∀ᵐx∂round (I k).dim,|nonoscRatio (P:=P) i t x|≤N)
    (hVal:∀ᵐx∂round (I k).dim,nonoscMarker (P:=P) i t x=P.list.f i x*nonoscRatio (P:=P) i t x)
    (hGrad:∀ᵐx∂round (I k).dim,S.nonoscD₀ i t x=P.list.f i x • S.nonoscRatioGradient i t x)
    (hZero:∀ᵐx∂round (I k).dim,P.sec10Psi i t x=0→nonoscRatio (P:=P) i t x=0∧S.nonoscRatioGradient i t x=0)
    (hMul:∀η:Amb (I k).dim→ℝ,ContDiff ℝ ∞ η→
      (∫x,η x^2*‖S.nonoscRatioGradient i t x‖^2∂round (I k).dim)≤Q*(∫x,t⁻¹*η x^2+‖gradS η x‖^2∂round (I k).dim)):
    let n:=(I k).dim
    let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
    let E:=P.phaseSupportBand i t
    let Z:=∫x in E,‖roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k) (P.phasePredecessor i) x‖^2∂round n
    let V:=∫x in E,‖roundH2Gradient (P.phasePredecessor i) x‖^2∂round n
    let F:=∫x,currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight x∂weighted (I k).ρ
    let D:=N^2*(∫x in E,((I k).ρ x*P.list.f i x)^2*(1-hsSq (complement (I k).A x))∂round n)
    let J₀:=3*(2*(3*Q+N^2)*Z+N^2*(r.s k)^2*t*V+traceConstant 16*(r.s k)*b^(49/100:ℝ)*F)
    let J₁:=30*((3*N+2*Real.sqrt (2*Q))^2*Z+4*N^2*(r.s k)^2*t*V+
        2*traceConstant 16*(r.s k)*b^(49/100:ℝ)*F)
    let m:=nonoscMarker (P:=P) i t
    let dm:=S.nonoscGradient i t
    normalDefect (I k).ρ (I k).A m≤D ∧
    (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dm) Y)^2≤J₀*roundFieldCost n (b*t) Y)∧
    ∃ hm:VolumeHOne m dm,∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hm.1.toLp m) (hm.2.1.toLp dm)) Y)^2≤
      J₁*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=by
  intro n hn E Z V F D J₀ J₁ m dm
  have hZ:0≤Z:=integral_nonneg fun _=>sq_nonneg _
  have hV:0≤V:=integral_nonneg fun _=>sq_nonneg _
  have hWM:∀x,0≤(P.Q i).weight x:=fun x=>((P.Q i).weight_bounded (r.scale_pos k).le).1 x
  have hF:0≤F:=integral_nonneg_of_ae ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>div_nonneg (hx.2.2.1 _) (hWM x))
  have hSupp:∀ᵐx∂round n,x∉E→nonoscRatio (P:=P) i t x=0:=by
    filter_upwards [hZero] with x hx he
    apply (hx ?_).1
    by_contra hψ
    apply he
    have hA:=(activationEnlargement_support hK hψ).1
    have he':(P.ctx i t x) 0=r.a k x/amplitudeLevel i:=rfl
    exact ⟨by rw [←he'];exact ⟨hA.1.le,hA.2.le⟩,(P.sec10Psi_support hj hK i hi t x hψ).1⟩
  have hρf:MemLp ((I k).ρ*P.list.f i) 2 (round n):=memLp_roundSupport (round_support n)
    ((I k).pair.1.continuous.mul (P.list.f_smooth i).continuous)
  have hDef:=local_normal_defect_multiplier hn (I k).pair hρf hξ.1.aestronglyMeasurable hξB
    E (P.phaseSupportBand_measurable i t) (hVal.mono fun x hx=>hx.trans (mul_comm _ _)) hSupp
  have hm:=S.nonoscMarker_jet i hi ht
  refine ⟨hDef,?_,hm,?_⟩
  · intro Y hY hTan
    have ha:=S.nonosc_current_row hj hK i hi BN ht hb hsmall hN hQ hξ hξB hGrad hZero hMul hY hTan
    have hCost:0≤roundFieldCost n (b*t) Y:=integral_nonneg fun x=>add_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg hb.1.le ht.1.le)) (sq_nonneg _)) (sq_nonneg _)
    exact nonoscillatory_current_squared_budget hN hQ (r.scale_pos k).le ht.1.le hb hZ hV hF hCost ha
  · intro Y hY hTan
    rw [weakAnnulusNormalCurl_pair hn (I k).pair hm Y]
    let Y₀:SmoothRankThreeFields n:=⟨Y,hY⟩
    have ha:=S.nonosc_curl_row hj hK i hi BN ht hb hsmall hN hQ hξ hξB hGrad hZero hMul hVal Y₀ hTan
    have hCost:0≤(∫x in (Set.univ:Set (Amb n)),(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=integral_nonneg fun _=>by
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg hb.1.le ht.1.le)) (sq_nonneg _)) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    rw [Measure.restrict_univ] at hCost
    have hJ:=rankThree_tangent_jet_upper hn (mul_pos hb.1 ht.1) hsmall Y₀ hTan
    have hJ':‖rankThreeSobolevJet n (b*t) Y₀‖^2≤10*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=by
      simpa only [Y₀,add_comm] using hJ
    exact nonoscillatory_curl_squared_budget hN hQ (r.scale_pos k).le ht.1.le hb hZ hV hF hCost (norm_nonneg _) hJ' ha

end ActualPhaseP18Data
end YauGap.Recovery
