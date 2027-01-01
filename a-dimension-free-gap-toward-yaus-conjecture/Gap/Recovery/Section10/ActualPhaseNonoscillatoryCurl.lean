module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryCurrent
public import Gap.Recovery.WeakNormalCurlPairing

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

/-- The leading nonoscillatory curl on the original same physical row.
The differentiated-phase remainder is exactly zero, not assumed small. -/
theorem nonosc_curl_row (hj:j∈Finset.Icc 2 J)(hK:0<K)(i:ℕ)(hi:i∈P.indices)
    (BN:Transport.Range (P.Q i) (1/8) 16 T){t b:ℝ}(ht:t∈Ioc 0 T)(hb:b∈Ioc 0 1)(hsmall:b*t≤1)
    {N Q:ℝ}(hN:0≤N)(hQ:0≤Q)
    (hξ:VolumeHOne (nonoscRatio (P:=P) i t) (S.nonoscRatioGradient i t))
    (hξB:∀ᵐx∂round (I k).dim,|nonoscRatio (P:=P) i t x|≤N)
    (hGrad:∀ᵐx∂round (I k).dim,S.nonoscD₀ i t x=P.list.f i x • S.nonoscRatioGradient i t x)
    (hZero:∀ᵐx∂round (I k).dim,P.sec10Psi i t x=0→nonoscRatio (P:=P) i t x=0∧S.nonoscRatioGradient i t x=0)
    (hMul:∀η:Amb (I k).dim→ℝ,ContDiff ℝ ∞ η→
      (∫x,η x^2*‖S.nonoscRatioGradient i t x‖^2∂round (I k).dim)≤Q*(∫x,t⁻¹*η x^2+‖gradS η x‖^2∂round (I k).dim))
    (hVal:∀ᵐx∂round (I k).dim,nonoscMarker (P:=P) i t x=P.list.f i x*nonoscRatio (P:=P) i t x)
    (Y:SmoothRankThreeFields (I k).dim)(hTan:TangentRankThree Y.val):
    let n:=(I k).dim
    let E:=P.phaseSupportBand i t
    let Z:=∫x in E,‖roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k) (P.phasePredecessor i) x‖^2∂round n
    let V:=∫x in E,‖roundH2Gradient (P.phasePredecessor i) x‖^2∂round n
    let F:=∫x,currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight x∂weighted (I k).ρ
    |∫x,normalTensorSobolevPair (I k).ρ (nonoscMarker (P:=P) i t) (I k).A (S.nonoscGradient i t) Y.val x∂round n|≤
      ((3*N+2*Real.sqrt (2*Q))*Real.sqrt Z+
        2*r.s k*N*Real.sqrt (b*t)*Real.sqrt V+
        Real.sqrt ((2*traceConstant 16)*(r.s k)*b^(49/100:ℝ)*F))*‖rankThreeSobolevJet n (b*t) Y‖:=by
  intro n E Z V F
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hE:MeasurableSet E:=P.phaseSupportBand_measurable i t
  have hSupp:∀ᵐx∂round n,x∉E→nonoscRatio (P:=P) i t x=0∧S.nonoscRatioGradient i t x=0:=by
    filter_upwards [hZero] with x hx he
    apply hx
    by_contra hψ
    apply he
    have hA:=(activationEnlargement_support hK hψ).1
    have he':(P.ctx i t x) 0=r.a k x/amplitudeLevel i:=rfl
    exact ⟨by rw [←he'];exact ⟨hA.1.le,hA.2.le⟩,(P.sec10Psi_support hj hK i hi t x hψ).1⟩
  have hSupport:=S.nonoscD₀_support hj hK i hi ht (hZero.mono fun _ hx hz=>(hx hz).1)
  have hD:=S.nonoscD₀_tangent_memLp i hi ht hξB hξ hGrad
  have hF:Integrable (currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight) (weighted (I k).ρ):=
    (S.nonoscFisher_row hj hK i hi ht hN hξB (hZero.mono fun _ hx hz=>(hx hz).1)).1
  have hMul':=shorter_scalar_multiplier hn (mul_pos hb.1 ht.1) (mul_le_of_le_one_left ht.1.le hb.2) hQ hMul
  have hG:∀ᵐx∂round n,S.nonoscGradient i t x-nonoscRatio (P:=P) i t x • gradS (P.list.f i) x=
    P.list.f i x • S.nonoscRatioGradient i t x:=hGrad
  have hSplit:(fun x=>P.list.f i x • S.nonoscRatioGradient i t x)=ᵐ[round n] S.nonoscD₀ i t+0:=
    hGrad.mono fun x hx=>by simpa only [Pi.add_apply,Pi.zero_apply,add_zero] using hx.symm
  have hm:=S.nonoscMarker_jet i hi ht
  have h:=phase_leading_curl_split_budget (I k).dim_ge BN ht hb hsmall (P.list.f_smooth i) hm hξ hN hQ
    hξB (P.phasePredecessor i) (P.phasePredecessor_charge i) hVal hG E hE hSupp hSplit hD.1
    (MemLp.zero) hD.2 hSupport.2.1 hSupport.2.2 hF (fun {η} hη=>hMul' η hη) Y hTan
  have hz (x:Amb n):Geometry.wedgeRankThree (0:Amb n) (complement (I k).A x)=0:=
    (wedgeTensorFirstLinear (complement (I k).A x)).map_zero
  simpa [Z,V,F,hz] using h

end ActualPhaseP18Data
end YauGap.Recovery
