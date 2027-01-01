module
public import Gap.Recovery.ActualPhaseP31TransportBracket
public import Gap.Recovery.Section10.ActualPhaseOscillatingCurrentTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace TensorProduct
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 3000000 in
theorem actual_phase_P31_transported_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
    {N M:ℝ}(hN:0≤N)(hM:0≤M)(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M)
    {d R:ℝ}(hd:0<d)(hR:0≤R):
    ∃ H≥0,∀ᶠ k in atTop,∀ {δ:ℝ}(hδ:0<δ)(S:ActualPhaseP18Data (Q.row k) δ C hδ)
    {b:ℝ}(hb:b∈Ioc 0 1),
    let l:=k+Q.offset;let P:=Q.row k;let n:=(I l).dim;let s:=r.s l
    ∀(a:ℕ→ℝ→ℝ)(ha:∀i∈P.indices,∀t∈Ioc 0 (T l),0<a i t∧a i t≤b*t)
      (ham:∀i∈P.indices,Measurable (a i))
      (G:ℕ→ℝ→Lp ℝ 2 (weighted (I l).ρ)),
      (∀i∈P.indices,∀t∈Ioc 0 (T l),∀ᵐx∂weighted (I l).ρ,|G i t x|≤R)→
      (∀i∈P.indices,∀t∈Ioc 0 (T l),∀ᵐx∂weighted (I l).ρ,(G i t x)^2≤R*(P.Q i).weight x)→
      let F i t:=(weightedGraphShift (zero_lt_two.trans_le (I l).dim_ge) (p l) (I l).pair.1.continuous
        (mul_pos hd (r.scale_pos l))).symm (G i t)
      let U i t x:=s⁻¹ • (∫v in a i t..b*t,fixedSpaceHeat n v
        (killingCurrent (weakChargeCurrent (I l).ρ (I l).A (S.phaseOscillatingD φ i t))) x)
      recoveryBracket P.indices P.list.weight (T l)
        (fun i t=>∫⁻x,ENNReal.ofReal (s*‖roundH2Gradient (F i t) x‖^2*‖U i t x‖^2)∂round n)≤ENNReal.ofReal H:=by
  obtain ⟨G,hG,hTail⟩:=actual_phase_P29_current_tail Q hj hK hC
  obtain ⟨B₁,hB₁,hRamp⟩:=risingCutoff_deriv_bound (by norm_num:(1/3:ℝ)<2/3)
  let v:=c j*(1/4:ℝ)^4
  let U:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
  let A:=transportConstant 16*(2*B₁^2/v*C+2*N^2/v*(U*4))
  let H:=R/d*A+80*R^2*(G+1)
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  have hU:0≤U:=by unfold U;positivity
  have htc:0≤transportConstant 16:=by unfold transportConstant massConstant;positivity
  have hAA:0≤2*B₁^2/v*C+2*N^2/v*(U*4):=by positivity
  have hA:0≤A:=mul_nonneg htc hAA
  refine ⟨H,by unfold H;positivity,?_⟩
  filter_upwards [hTail hφ hφB hN hM hφD hφDD 1 zero_lt_one] with k hk
  intro δ hδ S b hb l P n s a ha ham F hF hFW
  obtain ⟨D,hD,hCost⟩:=hk hδ S hb
  have hT:(T l)≤1:=(Q.hT k).2.trans (by norm_num)
  have hTrace:=S.phaseP31Oscillating_annulus_trace_sum (Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩) hK
    (fun i hi=>(Q.wide k i hi).hU) (Q.hNorm k) (Q.normal k) hφ hφB hN hB₁ hφD hRamp hb a ha
  have hBnd:=S.actual_P31_oscillating_transport_bracket hφ hb hd hR hT a ha ham F hF hFW D hD
  have hpow:b^(2*Comparison.gainExponent)≤1:=Real.rpow_le_one hb.1.le hb.2 (by unfold Comparison.gainExponent;norm_num)
  have hPow2:b^(49/100:ℝ)≤1:=Real.rpow_le_one hb.1.le hb.2 (by norm_num)
  have hAtrace:(∑i∈P.indices,P.list.weight i*(∫⁻t,∫⁻x,
      ‖s⁻¹ • (∫z in a i t..b*t,∫y,kernel n z x y•S.phaseP31OscillatingY φ i t y∂weighted (I l).ρ)‖ₑ^2
        ∂(P.Q i).law∂logTime (T l)))≤ENNReal.ofReal A:=by
    refine hTrace.trans ?_
    change ENNReal.ofReal (transportConstant 16*b^(2*Comparison.gainExponent))*
      (ENNReal.ofReal (2*B₁^2/v)*ENNReal.ofReal C+ENNReal.ofReal (2*N^2/v)*ENNReal.ofReal (U*4))≤ENNReal.ofReal A
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right htc hpow)) le_rfl).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity :0≤2*B₁^2/v),←ENNReal.ofReal_mul (by positivity :0≤2*N^2/v),
      ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul htc]
  have hDcost:=hCost.trans (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hG hPow2)) le_rfl)
  refine hBnd.trans ((add_le_add (mul_le_mul' le_rfl hAtrace) (mul_le_mul' le_rfl hDcost)).trans_eq ?_)
  unfold H
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (div_nonneg hR hd.le),
    ENNReal.ofReal_mul (by positivity:0≤80*R^2),ENNReal.ofReal_add hG zero_le_one]
end YauGap.Recovery
