module
public import Gap.Recovery.Section10.ActualPhaseP29TransportRow

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 2200000 in
theorem actual_phase_P29_transport_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ G>0,∃ M≥0,∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      {N N':ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤N'),
      ∀ ε>0,∀ᶠ k in atTop,∀ {δ:ℝ}(hδ:0<δ)(hδ₁:δ≤1)(S:ActualPhaseP18Data (Q.row k) δ C hδ)
      {b:ℝ}(hb:b∈Ioc 0 1)(a:ℕ→ℝ→ℝ)(ha:∀i∈(Q.row k).indices,∀t∈Ioc 0 (T (k+Q.offset)),0<a i t∧a i t≤b*t),
      let l:=k+Q.offset;let P:=Q.row k;let n:=(I l).dim;let s:=r.s l;let τ:=weighted (I l).ρ
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (S.second.enlargedValue i t x*‖∫v in a i t..b*t,
          fixedSpaceHeat n v (killingCurrent (weakChargeCurrent (I l).ρ (I l).A (S.phaseOscillatingD φ i t))) x‖^2)∂τ)
      ≤ENNReal.ofReal (G*s^2)*(ENNReal.ofReal (M*b^(49/100:ℝ))+ENNReal.ofReal ε):=by
  obtain ⟨G,hG,hRow⟩:=selected_phase_P29_transport_row L j hj c hc hK
  obtain ⟨M,hM,hCur⟩:=actual_phase_P29_current_tail Q hj hK hC
  refine ⟨G,hG,M,hM,?_⟩
  intro φ hφ hφB N N' hN hN' hφD hφDD ε hε
  filter_upwards [hCur hφ hφB hN hN' hφD hφDD ε hε] with k hk
  intro δ hδ hδ₁ S b hb a ha l P n s τ
  obtain ⟨J₀,hJ₀,hJ⟩:=hk hδ S hb
  have hs:0<s:=r.scale_pos l
  have hF:0≤G*s:=by positivity
  have hBound:recoveryBracket P.indices P.list.weight (T l)
      (fun i t=>ENNReal.ofReal (J₀ i t))≤ENNReal.ofReal s*
        (ENNReal.ofReal (M*b^(49/100:ℝ))+ENNReal.ofReal ε):=by
    have he:=mul_le_mul' (a:=ENNReal.ofReal s) (b:=ENNReal.ofReal s) le_rfl hJ
    rw [←mul_assoc,←ENNReal.ofReal_mul hs.le,mul_inv_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul] at he
    exact he
  let F i t:=ENNReal.ofReal (J₀ i t)
  refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=fun i t=>ENNReal.ofReal (G*s)*F i t) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time (T l)] with t ht
    have h:=hRow I r p Nmin (Q.hJ k) P (Q.normal k) S hδ₁ hφ i hi ht hb
      (ha i hi t ht).1 (ha i hi t ht).2 (ht.2.trans ((Q.hT k).2.trans (by norm_num))) (hJ₀ i hi t ht).1 (hJ₀ i hi t ht).2
    rw [←ENNReal.ofReal_mul hF]
    exact h
  · have he:recoveryBracket P.indices P.list.weight (T l) (fun i t=>ENNReal.ofReal (G*s)*F i t)=
        ENNReal.ofReal (G*s)*recoveryBracket P.indices P.list.weight (T l) F:=by
      unfold recoveryBracket
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ac_rfl
    rw [he]
    refine (mul_le_mul' le_rfl hBound).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul hF]
    congr 1
    ring
end YauGap.Recovery
