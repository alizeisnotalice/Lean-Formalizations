module
public import Gap.Recovery.ActualPhaseP31TransportRow
public import Gap.Recovery.ActualPhaseP31TransportBorel

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace TensorProduct
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

set_option maxHeartbeats 3500000 in
theorem actual_P31_oscillating_transport_bracket
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    {b d M:ℝ}(hb:b∈Ioc 0 1)(hd:0<d)(hM:0≤M)(hT:T≤1)
    (a:ℕ→ℝ→ℝ)(ha:∀i∈P.indices,∀t∈Ioc 0 T,0<a i t∧a i t≤b*t)
    (ham:∀i∈P.indices,Measurable (a i))
    (G:ℕ→ℝ→Lp ℝ 2 (weighted (I k).ρ))
    (hG:∀i∈P.indices,∀t∈Ioc 0 T,∀ᵐx∂weighted (I k).ρ,|G i t x|≤M)
    (hGW:∀i∈P.indices,∀t∈Ioc 0 T,∀ᵐx∂weighted (I k).ρ,(G i t x)^2≤M*(P.Q i).weight x)
    (D:ℕ→ℝ→ℝ)
    (hDual:∀i∈P.indices,∀t∈Ioc 0 T,0≤D i t ∧ ∀Y:Amb (I k).dim→Amb (I k).dim,ContDiff ℝ ∞ Y→
      (∀x,‖x‖=Real.sqrt (I k).dim→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair (I k).dim (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t)) Y)^2≤
        D i t*roundFieldCost (I k).dim (b*t) Y) :
    let n:=(I k).dim;let s:=r.s k;let τ:=weighted (I k).ρ
    let F i t:=(weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
        (mul_pos hd (r.scale_pos k))).symm (G i t)
    let V i t x:=s⁻¹ • (∫v in a i t..b*t,fixedSpaceHeat n v
      (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x)
    recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (s*‖roundH2Gradient (F i t) x‖^2*‖V i t x‖^2)∂round n)≤
      ENNReal.ofReal (M/d)*(∑i∈P.indices,P.list.weight i*(∫⁻t,∫⁻x,
        ‖s⁻¹ • (∫v in a i t..b*t,∫y,kernel n v x y•S.phaseP31OscillatingY φ i t y∂τ)‖ₑ^2
          ∂(P.Q i).law∂logTime T))+
      ENNReal.ofReal (80*M^2)*(ENNReal.ofReal (s⁻¹)*recoveryBracket P.indices P.list.weight T
        (fun i t=>ENNReal.ofReal (D i t))) :=by
  intro n s τ F V
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let Q i t:=∫⁻x,‖s⁻¹ • (∫v in a i t..b*t,∫y,kernel n v x y•S.phaseP31OscillatingY φ i t y∂τ)‖ₑ^2∂(P.Q i).law
  let Win i:=if hi:i∈P.indices then (moving_before_transport_borel (τ:=τ) (S.phaseP31OscillatingY_joint_measurable hφ i hi)
    (ham i hi) (measurable_const.mul measurable_id : Measurable (fun t:ℝ=>b*t))).choose else fun _=>0
  have hWin i (hi:i∈P.indices):Measurable (Win i):=by
    simp only [Win,dite_eq_left hi]
    exact (moving_before_transport_borel (τ:=τ) (S.phaseP31OscillatingY_joint_measurable hφ i hi)
      (ham i hi) (measurable_const.mul measurable_id : Measurable (fun t:ℝ=>b*t))).choose_spec.1
  let R i t:=∫⁻x,‖s⁻¹ • Win i (t,x)‖ₑ^2∂(P.Q i).law
  have hR i (hi:i∈P.indices):Measurable (R i):=by
    let _ : IsFiniteMeasure (P.Q i).law:=law_finite (P.Q i) (r.scale_pos k).le
    exact (((hWin i hi).const_smul s⁻¹).enorm.pow_const (2:ℕ)).lintegral_prod_right'
  have hEq i (hi:i∈P.indices) t (ht:t∈Ioc 0 T):R i t=Q i t:=by
    apply lintegral_congr
    intro x
    have he := (moving_before_transport_borel (τ:=τ) (S.phaseP31OscillatingY_joint_measurable hφ i hi)
      (ham i hi) (measurable_const.mul measurable_id : Measurable (fun t:ℝ=>b*t))).choose_spec.2 t (ha i hi t ht).2 x
    change ‖s⁻¹ • Win i (t,x)‖ₑ^2=_
    simp only [Win,dite_eq_left hi,he,Pi.mul_apply]
    rfl
  have hRQ:recoveryBracket P.indices P.list.weight T R=recoveryBracket P.indices P.list.weight T Q:=by
    apply le_antisymm <;> apply recoveryBracket_mono_ae <;> intro i hi <;>
      filter_upwards [Comparison.ae_time T] with t ht
    · exact (hEq i hi t ht).le
    · exact (hEq i hi t ht).ge
  let A:=ENNReal.ofReal (M/d)
  let B₀:=ENNReal.ofReal (80*M^2)
  let E:=ENNReal.ofReal s⁻¹
  refine (recoveryBracket_mono_ae P.indices P.list.weight T
    (G:=fun i t=>A*R i t+B₀*(E*ENNReal.ofReal (D i t))) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    rw [hEq i hi t ht]
    exact S.actual_P31_oscillating_transport_row hφ i hi ht hb (ha i hi t ht).1 (ha i hi t ht).2
      (ht.2.trans hT) (hDual i hi t ht).1 hd hM (G i t) (hG i hi t ht) (hGW i hi t ht) (hDual i hi t ht).2
  · rw [recoveryBracket_add _ _ _ (fun i hi=>(hR i hi).const_mul A),recoveryBracket_const_mul _ _ _ hR,hRQ]
    have he:recoveryBracket P.indices P.list.weight T (fun i t=>B₀*(E*ENNReal.ofReal (D i t)))=
        B₀*(E*recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal (D i t))):=by
      unfold recoveryBracket
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      unfold B₀ E
      ac_rfl
    rw [he]
    rfl

end ActualPhaseP18Data
end YauGap.Recovery
