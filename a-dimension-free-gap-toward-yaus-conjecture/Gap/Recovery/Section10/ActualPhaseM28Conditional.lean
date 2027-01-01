module
public import Gap.Recovery.Section10.ActualPhaseP32OscTailComplete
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
theorem actual_phase_M28_of_original_P31
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀k j l,(Q.row k).O.N j≤l→(Q.row k).O.up j l=0∧(Q.row k).O.un j l=0)
    (hj:2≤j)(hK:0<K)(hV:0≤V)(hPg:0≤Pg)(hPv:0≤Pv)(hL:LipschitzWith L dyadicAmplitudeCutoff)
    {Pang:ℝ}(hPa:0≤Pang)
    (hAngle:∀k,∀ε∈Ioc (0:ℝ) (1/2),∀W:ℕ→Amb (I (k+Q.offset)).dim→ℝ,
      (∀i,Charge (W i))→(∀i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
      (∀i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)))
    {C:ℝ}(hC:0≤C)(N₀:∀k,PhaseNormalSampling (I (k+Q.offset)).A)
    (S:∀δ:ℝ,∀hδ:0<δ,∀k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ)
    (hP31:∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      {N M:ℝ}(hN:0≤N)(hM:0≤M)(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M),
      ∀ {h:ℝ}(hh:h∈Ioc 0 1),∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ hδ:0<δ,
        ∀ (Y:∀k,ActualPhaseP32BaseData (Q.row k) hφ.continuous.measurable hφB h),
        ∀ ℓ,2≤ℓ→∃ W≥0,∀ᶠ k in atTop,
          let l:=k+Q.offset
          recoveryBracket (Q.row k).indices (Q.row k).list.weight (T l)
            (fun i t=>∫⁻x,ENNReal.ofReal (r.s l*(Y k).unweightedWedgeCost (S δ hδ k) ℓ i t x)∂round (I l).dim)≤ENNReal.ofReal W):
    ∃ G≥0,∀ d>0,∀ h∈Ioc (0:ℝ) (1/2),
      limsup (fun k=>(Q.row k).list.displacement d h) atTop≤ENNReal.ofReal (G*h^(49/200:ℝ)):=by
  obtain ⟨Dψ,hDψ,hψD⟩:=phasePlateauRoot_deriv_bound (by norm_num:(1:ℝ)/4<1/2) (by norm_num: (3:ℝ)<4)
  obtain ⟨A,hA,G,hG,hOsc⟩:=actual_phase_P32_osc_tail_complete Q hZero hj hK hV hPg hPv hL hPa hAngle hC N₀ S
  obtain ⟨M,hM,hFreq⟩:=actual_phase_P32_physical_frequency_receiver Q hj hK hC S
    phaseAmplitudeProfile_smooth phaseAmplitudeProfile_between phaseAmplitudeProfile_one hDψ hψD
  let M₀:=36*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
  have hM₀:0≤M₀:=by unfold M₀;positivity
  have hMass(k:ℕ):(Q.row k).list.mass≤ENNReal.ofReal M₀:=by
    have hm:=Q.boundedMass k
    rw [show (12:ℝ≥0∞)=ENNReal.ofReal 12 by norm_num,show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,
      ←ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))] at hm
    exact hm.trans_eq (by congr 1;unfold M₀;ring)
  have hSmall:∀ᶠ h:ℝ in 𝓝 0,2*A*h^(49/100:ℝ)<1:=by
    have hCont:ContinuousAt (fun h:ℝ=>2*A*h^(49/100:ℝ)) 0:=
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 (49/100:ℝ) (Or.inr (by norm_num)) ))
    apply hCont.eventually_lt
    · exact continuousAt_const
    · simp [Real.zero_rpow (by norm_num: (49/100:ℝ)≠0)]
  obtain ⟨ε,hε,hεsmall⟩:=Metric.eventually_nhds_iff.mp hSmall
  let C₀:=2*G+M+2*M₀/(ε^(49/200:ℝ))
  have hC₀:0≤C₀:=by unfold C₀;positivity
  apply actual_m28_of_physical_frequency (fun k=>(I (k+Q.offset)).dim)
    (fun k=>zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (fun k=>(Q.row k).list)
    ENNReal.ofReal_ne_top hMass hC₀
  intro h hh hhhalf freq
  by_cases he:h<ε
  · have hh':h∈Ioc 0 1:=⟨hh,hhhalf.trans (by norm_num)⟩
    have hSm:2*A*h^(49/100:ℝ)≤1:=(hεsmall (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hh.le];exact he)).le
    obtain ⟨hR,hRi⟩:=hOsc (phaseCos_smooth freq) (phaseCos_bound freq) (abs_nonneg _) (sq_nonneg _)
      (phaseCos_deriv_bound freq) (phaseCos_second_deriv_bound freq) hh' hSm
      (hP31 (phaseCos_smooth freq) (phaseCos_bound freq) (abs_nonneg _) (sq_nonneg _) (phaseCos_deriv_bound freq) (phaseCos_second_deriv_bound freq) hh')
    obtain ⟨hJ,hJi⟩:=hOsc (phaseSin_smooth freq) (phaseSin_bound freq) (abs_nonneg _) (sq_nonneg _)
      (phaseSin_deriv_bound freq) (phaseSin_second_deriv_bound freq) hh' hSm
      (hP31 (phaseSin_smooth freq) (phaseSin_bound freq) (abs_nonneg _) (sq_nonneg _) (phaseSin_deriv_bound freq) (phaseSin_second_deriv_bound freq) hh')
    refine (hFreq freq hh' hG hR hJ ?_).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by unfold C₀;linarith only [show 0≤2*M₀/ε^(49/200:ℝ) by positivity]) (Real.rpow_nonneg hh.le _)))
    filter_upwards [hRi,hJi] with δ hR' hJ'
    filter_upwards [hR',hJ'] with k hr hj
    exact fun hδ i hi=>⟨hr hδ i hi,hj hδ i hi⟩
  · have hLarge (k:ℕ):(Q.row k).list.physicalFrequencyBracket h freq≤ENNReal.ofReal (2*M₀):=by
      rw [←RecoveryGradientList.physicalPhaseLaw_frequency]
      let μ:=(Q.row k).list.physicalPhaseLaw h
      calc
        _≤∫⁻ _ : ℝ, (2:ℝ≥0∞)∂μ:=by
          apply lintegral_mono
          intro z
          unfold cosineDefect
          rw [←ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal (by linarith only [Real.neg_one_le_cos (freq*z)])
        _≤_:=by
          rw [lintegral_const,RecoveryGradientList.physicalPhaseLaw_mass _ (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) hh,
            ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2),ENNReal.ofReal_ofNat]
          exact mul_le_mul' le_rfl (hMass k)
    have he':ε≤h:=le_of_not_gt he
    have hePow:0<ε^(49/200:ℝ):=Real.rpow_pos_of_pos hε _
    have hhPow:ε^(49/200:ℝ)≤h^(49/200:ℝ):=Real.rpow_le_rpow hε.le he' (by norm_num)
    refine ((limsup_le_limsup (Eventually.of_forall hLarge)).trans_eq (limsup_const _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have heq:2*M₀=(2*M₀/ε^(49/200:ℝ))*ε^(49/200:ℝ):=by field_simp [hePow.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hhPow (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by unfold C₀;linarith) (Real.rpow_nonneg hh.le _))
end YauGap.Recovery
