module
public import Gap.Recovery.Section10.ActualPhaseP32PhysicalFrequencyReceiver
public import Gap.Recovery.Section10.ActualPhaseP32TrigonometricBounds
public import Gap.Recovery.Section10.ActualPhaseP29Complete
public import Gap.Recovery.Section10.ActualPhaseP30Complete
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 3500000 in
theorem actual_phase_P32_osc_tail_complete
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀k j l,(Q.row k).O.N j≤l→(Q.row k).O.up j l=0∧(Q.row k).O.un j l=0)
    (hj:2≤j)(hK:0<K)(hV:0≤V)(hPg:0≤Pg)(hPv:0≤Pv)(hL:LipschitzWith L dyadicAmplitudeCutoff)
    {Pang:ℝ}(hPa:0≤Pang)
    (hAngle:∀k,∀ε∈Ioc (0:ℝ) (1/2),∀W:ℕ→Amb (I (k+Q.offset)).dim→ℝ,
      (∀i,Charge (W i))→(∀i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
      (∀i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)))
    {C:ℝ}(hC:0≤C)(N₀:∀k,PhaseNormalSampling (I (k+Q.offset)).A)
    (S:∀δ:ℝ,∀hδ:0<δ,∀k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ):
    ∃ A>0,∃ G≥0,
      ∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      {N M:ℝ}(hN:0≤N)(hM:0≤M)(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M),
      ∀ {h:ℝ}(hh:h∈Ioc 0 1)(hSmall:2*A*h^(49/100:ℝ)≤1),
      (∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ hδ:0<δ,
        ∀ (Y:∀k,ActualPhaseP32BaseData (Q.row k) hφ.continuous.measurable hφB h),
        ∀ ℓ,2≤ℓ→∃ W≥0,∀ᶠ k in atTop,
          let l:=k+Q.offset
          recoveryBracket (Q.row k).indices (Q.row k).list.weight (T l)
            (fun i t=>∫⁻x,ENNReal.ofReal (r.s l*(Y k).unweightedWedgeCost (S δ hδ k) ℓ i t x)∂round (I l).dim)≤ENNReal.ofReal W)→
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        ENNReal.ofReal |phaseP32RoundAggregate (P:=Q.row k) hφ.continuous.measurable hφB
          ((S δ hδ k).second.displacementMarkerGradient (phaseAmplitudeProfile*φ)) h| else 0)≤
        ENNReal.ofReal (G*h^(49/200:ℝ)) ∧
      (∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ᶠ k in atTop,∀hδ:0<δ,∀i∈(Q.row k).indices,
        Integrable (fun t=>r.s (k+Q.offset)*(∫x,⟪(S δ hδ k).second.displacementMarkerGradient (phaseAmplitudeProfile*φ) i t x,
          roundH2Gradient (phaseScaledGraph (P:=Q.row k) hφ.continuous.measurable hφB h i t) x⟫_ℝ∂round (I (k+Q.offset)).dim)) (logTime (T (k+Q.offset)))):=by
  obtain ⟨A₁,hA₁,G₁,hG₁,h29⟩:=actual_phase_P29_complete Q hj hK hC
  obtain ⟨A₂,hA₂,G₂,hG₂,h30⟩:=actual_phase_P30_complete Q hZero hj hK hV hPg hPv hL hPa hAngle hC N₀ S
  obtain ⟨Dχ,hDχ,hχ⟩:=risingCutoff_deriv_bound (by norm_num:(1:ℝ)/3<2/3)
  let A:=A₁+A₂
  let G:=2*G₂+(G₁+1+9*Dχ^2*C)+(G₁+Dχ^2*C)/2
  refine ⟨A,by unfold A;positivity,G,by unfold G;positivity,?_⟩
  intro φ hφ hφB N M hN hM hφD hφDD h hh hSmall hP31
  let ψ:=phaseAmplitudeProfile*φ
  obtain ⟨hψ,hψB,hψc,hSupp,⟨Dψ,hDψ,hψD⟩,Dp,hDp,Lip,hLip,hProf⟩:=phaseOsc_profile_bounds hφ hφB
  have hSm₁:2*A₁*h^(49/100:ℝ)≤1:=(mul_le_mul_of_nonneg_right (by unfold A;linarith) (Real.rpow_nonneg hh.1.le _)).trans hSmall
  have hSm₂:2*A₂*h^(49/100:ℝ)≤1:=(mul_le_mul_of_nonneg_right (by unfold A;linarith) (Real.rpow_nonneg hh.1.le _)).trans hSmall
  have hp:0<h^(49/100:ℝ):=Real.rpow_pos_of_pos hh.1 _
  have hP29:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ᶠ k in atTop,∀hδ:0<δ,
      let l:=k+Q.offset;let P:=Q.row k
      let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>ENNReal.ofReal (r.s l*‖F i t‖^2))≤
        ENNReal.ofReal (G₁*h^(49/100:ℝ))∧
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        ((S δ hδ k).second.enlargedValue i t x*⟪(I l).A x (F i t x),F i t x⟫_ℝ)∂weighted (I l).ρ)≤
        ENNReal.ofReal ((G₁+1)*h^(49/100:ℝ)):=by
    have hδSmall:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,δ≤h^(49/100:ℝ):=by
      have he:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,δ<h^(49/100:ℝ):=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)
      exact he.mono fun _ hδ=>hδ.le
    filter_upwards [hδSmall] with δ hδSm
    filter_upwards [h29 hφ hφB hN hM hφD hφDD (h^(49/100:ℝ)) hp] with k hk
    intro hδ
    obtain ⟨ha,hb⟩:=hk hh ⟨hh.1,le_rfl⟩ hδ hδSm hSm₁ (S δ hδ k)
    refine ⟨ha,hb.trans_eq ?_⟩
    rw [←ENNReal.ofReal_add (mul_nonneg hG₁ hp.le) hp.le]
    congr 1
    ring
  have hP30:=h30 hφ phaseAmplitudeProfile_smooth hφB phaseAmplitudeProfile_bound phaseAmplitudeProfile_one
    hN hM hDψ hφD hφDD hψD
    (fun v hv=>by by_contra hn;have he:=hSupp v hn;rw [abs_of_nonneg ((by linarith only [he.1]: (0:ℝ)≤v))] at hv;linarith only [hv,he.2]) hh hSm₂
  refine ⟨?_,?_⟩
  · exact actual_phase_P32_tail_receiver Q hZero hC hG₁ hG₂ S hφ hφB hψ hψB
      hDχ hDp hχ phaseTailProfile_smooth phaseTailProfile_bound phaseTailProfile_one phaseTailProfile_zero hProf
      hLip (by norm_num) (by norm_num) hSupp hh.1 hP29 hP30 hP31
  · filter_upwards [hP29] with δ h29'
    filter_upwards [h29'] with k hk
    intro hδ
    let s:=S δ hδ k
    let P:=Q.row k
    let l:=k+Q.offset
    have hForm:recoveryBracket P.indices P.list.weight (T l) s.second.formCost≤ENNReal.ofReal C:=by
      apply le_trans _ s.combinedBudget
      calc
        _≤recoveryBracket P.indices P.list.weight (T l) s.wJets.formCost+
           recoveryBracket P.indices P.list.weight (T l) s.second.formCost:=le_add_of_nonneg_left bot_le
        _≤_:=(le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
    have hVol:(∫⁻x,ENNReal.ofReal (r.s l*‖gradS (r.a l) x‖^2)∂round (I l).dim)≤ENNReal.ofReal 4:=
      (recovery_smooth_graph_volume_cost (p:=p l) (pair:=(I l).pair)
      (zero_lt_two.trans_le (I l).dim_ge) (r.scale_pos l) _ (r.smooth l).2.1).trans
        (ENNReal.ofReal_le_ofReal (Q.hNorm k))
    have hGrad:=s.second.sec10Marker_abs_gradient_budget_of_form hForm hψ hψB hDχ hDψ hχ hψD
    have hU:recoveryBracket P.indices P.list.weight (T l)
      (fun i t=>∫⁻x,ENNReal.ofReal (r.s l*‖s.second.displacementMarkerGradient ψ i t x‖^2)∂round (I l).dim)<⊤:=by
      exact hGrad.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
          (hVol.trans_lt ENNReal.ofReal_lt_top)⟩)
    exact phase_round_time_integrable hφ.continuous.measurable hφB (s.second.displacementMarkerGradient ψ)
      (fun i hi=>s.second.displacementMarkerGradient_measurable hψ i hi) hh.1.le hU ((hk hδ).1.trans_lt ENNReal.ofReal_lt_top)
end YauGap.Recovery
