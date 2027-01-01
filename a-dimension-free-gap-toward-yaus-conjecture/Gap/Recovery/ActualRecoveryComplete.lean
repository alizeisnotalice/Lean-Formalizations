module
public import Gap.Recovery.ActualPhaseM28Complete
public import Gap.Recovery.ActualRecoverySelectedContradiction
public import Gap.Recovery.ActualPhaseM13TailReceiver
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Limit InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

set_option maxHeartbeats 5000000 in
theorem actual_no_common_selected_response (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B):False:=by
  let p(k:ℕ):RoundDensityBounds (I k).ρ:=Classical.choice (exists_roundDensityBounds (I k).pair.1.continuous
    (fun x hx=>((I k).pair.2.2.2 x hx).1))
  obtain ⟨L,hL⟩:=dyadicAmplitudeCutoff_lipschitz
  let η:ℝ:=1/98304
  have hη:0<η:=by norm_num [η]
  obtain ⟨j,hj₀⟩:=exists_nat_gt (max (12287:ℝ) (baseMaskErrorConstant L/η))
  have hj':12287<(j:ℝ):=(le_max_left _ _).trans_lt hj₀
  have hj:12287≤j:=by exact_mod_cast hj'.le
  have hjR:0<(j:ℝ):=by linarith
  have hJ:baseMaskErrorConstant L / j < 1/98304:=by
    change baseMaskErrorConstant L/j<η
    apply (div_lt_iff₀ hjR).mpr
    have h:baseMaskErrorConstant L< (j:ℝ)*η:=(div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hj₀)
    simpa only [mul_comm] using h
  have hP:=phaseP31CommonProfile_requirements
  obtain ⟨Lf,hLf,hLd⟩:=hP.2.2.2.2
  obtain ⟨c,T,Pg,Pt,Pv,Pa,hc,hPg,hPt,hPv,hPa,Nmin,K,hK,σ,hσ,sign,hsign,α,V,hV,D,hD,B₀,hB₀,E,hE,Q,hZero,hUpper,hBase,hDef,hGrad,hAngle⟩:=
    exists_recovery_selected_tail_P31_full_cost I r p hL hj hJ
      (c₀:=1/512) (ci:=1/256) (Ci:=64) (C₀:=128) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hLf hLd (by norm_num) (by norm_num) (by norm_num)
  have hGrad' k:(∑ i∈(Q.row k).indices,ENNReal.ofReal (amplitudeLevel i)^2*
              (∫⁻t,∫⁻x in centralBand (1/256:ℝ) 64 ((signedCommonResponses (restrictCommonResponses r hσ) sign hsign).s (k+Q.offset)) ((Q.row k).Q i).scale t,
                ENNReal.ofReal (commonNormalizedScaleStressEnergy ((Q.row k).Q i) t x)∂((Q.row k).Q i).law∂logTime (T (k+Q.offset))))≤ENNReal.ofReal Pg:=by
    refine le_trans ?_ (hGrad k)
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul' le_rfl
    apply lintegral_mono
    intro t
    apply lintegral_mono_set
    intro x hx
    have hs:0<(signedCommonResponses (restrictCommonResponses r hσ) sign hsign).s (k+Q.offset):=
      (signedCommonResponses (restrictCommonResponses r hσ) sign hsign).scale_pos _
    exact ⟨(mul_le_mul_of_nonneg_right (by norm_num: (1/512:ℝ)≤1/256) hs.le).trans hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right (by norm_num: (64:ℝ)≤128) hs.le)⟩
  let X k:=Classical.choice (exists_P31_selected_costs (Q.row k) (Q.wide k) (hUpper k) (hBase k) (hDef k) (hGrad' k) (hAngle k))
  have hAngle' :=phaseP25_mixed_angle_from_shared Q (fun k η he W hW=>(hAngle k η he W hW).1)
  obtain ⟨G,hG,hM28⟩:=actual_phase_M28_complete Q hZero (by omega) hK hV hL hPg.le hPt.le hPv hPa.le X hAngle'
  exact recovery_selected_tail_contradiction Q hD hB₀ hE hG hM28
end YauGap.Recovery
