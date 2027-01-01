module
public import Gap.Recovery.Section10.ActualPhaseP27Bracket
public import Gap.Recovery.Section10.ActualPhaseP27UniformRow
public import Gap.Recovery.Section10.ActualPhaseP27CostMeasurable

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
open ActualPhaseP18Data

set_option maxHeartbeats 2500000 in
theorem actual_phase_p29_dominating_budget
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∀ (U:ℝ),0≤U→∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IW:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      (hT:T≤1)(hTU:∀i∈P.indices,2*T≤(P.Q i).U)
      (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
        (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
      {δ C:ℝ}{hδ:0<δ}(hδ₁:δ≤1)(hC:0≤C)(S:ActualPhaseP18Data P δ C hδ)
      {H:ℝ},
      let n:=(I k).dim
      let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
      let v:=c j*(1/4:ℝ)^4
      let W:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
      recoveryBracket P.indices P.list.weight T (fun i t=>
        ENNReal.ofReal U*(ENNReal.ofReal ((r.s k)⁻¹)*p27ZL (P:=P) i t+
        ENNReal.ofReal ((r.s k)⁻¹)*p27NL (P:=P) i t+
        ENNReal.ofReal (r.s k*T)*p27YL (P:=P) i t+
        ENNReal.ofReal (H^(49/200:ℝ))*(S.p27FL i t+(3*S.wJets.formCost i t+2*S.second.formCost i t)+S.p27ML i t)))≤
      ENNReal.ofReal U*(ENNReal.ofReal ((r.s k)⁻¹)*recoveryBracket P.indices P.list.weight T (p27ZL (P:=P))+
        ENNReal.ofReal ((r.s k)⁻¹)*recoveryBracket P.indices P.list.weight T (p27NL (P:=P))+
        ENNReal.ofReal (r.s k*T)*recoveryBracket P.indices P.list.weight T (p27YL (P:=P))+
        ENNReal.ofReal (H^(49/200:ℝ))*(ENNReal.ofReal ((2/v)*(10*C)+(2*4^2/v)*(W*4))+
          4*ENNReal.ofReal C)):=by
  intro U hU I B r p Nmin J k T α hJ P IW IN hT hTU hNorm δ C hδ hδ₁ hC S H n hn v W
  let a:=ENNReal.ofReal ((r.s k)⁻¹)
  let d:=ENNReal.ofReal (r.s k*T)
  let e:=ENNReal.ofReal (H^(49/200:ℝ))
  let z:=p27ZL (P:=P)
  let q:=p27NL (P:=P)
  let y:=p27YL (P:=P)
  let f:=S.p27FL
  let m:=S.p27ML
  let u:=ENNReal.ofReal U
  let w:=S.wJets.formCost
  let wF:=S.second.formCost
  let G i t:=u*(a*z i t+a*q i t+d*y i t+e*(f i t+(3*w i t+2*wF i t)+m i t))
  change recoveryBracket P.indices P.list.weight T G≤_
  have hz (i:ℕ)(hi:i∈P.indices):Measurable (z i):=(S.p27_cost_measurable i hi).1
  have hq (i:ℕ)(hi:i∈P.indices):Measurable (q i):=(S.p27_cost_measurable i hi).2.2.1
  have hy (i:ℕ)(hi:i∈P.indices):Measurable (y i):=(S.p27_cost_measurable i hi).2.1
  have hf (i:ℕ)(hi:i∈P.indices):Measurable (f i):=(S.p27_cost_measurable i hi).2.2.2.1
  have hm (i:ℕ)(hi:i∈P.indices):Measurable (m i):=(S.p27_cost_measurable i hi).2.2.2.2
  have hw(i:ℕ)(hi:i∈P.indices):Measurable (w i):=(S.phase_formCosts_measurable i hi).1
  have hwF(i:ℕ)(hi:i∈P.indices):Measurable (wF i):=(S.phase_formCosts_measurable i hi).2
  have hA₀(i:ℕ)(hi:i∈P.indices):Measurable (fun t=>a*z i t+a*q i t):=((hz i hi).const_mul _).add ((hq i hi).const_mul _)
  have hA₁(i:ℕ)(hi:i∈P.indices):Measurable (fun t=>a*z i t+a*q i t+d*y i t):=(hA₀ i hi).add ((hy i hi).const_mul _)
  have hB₀(i:ℕ)(hi:i∈P.indices):Measurable (fun t=>3*w i t+2*wF i t):=((hw i hi).const_mul _).add ((hwF i hi).const_mul _)
  have hB₁(i:ℕ)(hi:i∈P.indices):Measurable (fun t=>f i t+(3*w i t+2*wF i t)):=(hf i hi).add (hB₀ i hi)
  have hB₂(i:ℕ)(hi:i∈P.indices):Measurable (fun t=>f i t+(3*w i t+2*wF i t)+m i t):=(hB₁ i hi).add (hm i hi)
  unfold G
  rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>a*z i t+a*q i t+d*y i t+e*(f i t+(3*w i t+2*wF i t)+m i t)) (fun i hi=>(hA₁ i hi).add ((hB₂ i hi).const_mul e)),
    recoveryBracket_add _ _ _ (F:=fun i t=>a*z i t+a*q i t+d*y i t) hA₁,recoveryBracket_add _ _ _ (F:=fun i t=>a*z i t+a*q i t) hA₀,
    recoveryBracket_add _ _ _ (F:=fun i t=>a*z i t) (fun i hi=>(hz i hi).const_mul _),
    recoveryBracket_const_mul _ _ _ hz,recoveryBracket_const_mul _ _ _ hq,recoveryBracket_const_mul _ _ _ hy,
    recoveryBracket_const_mul _ _ _ (F:=fun i t=>f i t+(3*w i t+2*wF i t)+m i t) hB₂,recoveryBracket_add _ _ _ (F:=fun i t=>f i t+(3*w i t+2*wF i t)) hB₁,recoveryBracket_add _ _ _ hf,
    recoveryBracket_add _ _ _ (F:=fun i t=>3*w i t) (fun i hi=>(hw i hi).const_mul _),
    recoveryBracket_const_mul _ _ _ hw,recoveryBracket_const_mul _ _ _ hwF]
  apply mul_le_mul' le_rfl
  apply add_le_add le_rfl
  apply mul_le_mul' le_rfl
  have hFisher:=S.p27Fisher_sum (Finset.mem_Icc.mpr ⟨hj,hJ⟩) hK hTU hNorm hC
  have hM:recoveryBracket P.indices P.list.weight T m≤ENNReal.ofReal C:=by
    let u i t:=∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x)∂weighted (I k).ρ
    let v i t:=∫⁻x,ENNReal.ofReal (weakFisherDensity (I k).A (S.second.enlargedValue i t)
      (S.second.enlargedGradient S.ψJets i t) x)∂weighted (I k).ρ
    have hu(i:ℕ)(hi:i∈P.indices):Measurable (u i):=by
      let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
      exact (S.second.enlarged_value_measurable i hi).ennreal_ofReal.lintegral_prod_right'
    rw [show m=(fun i t=>u i t+v i t) by rfl,recoveryBracket_add _ _ _ hu]
    have h:=S.combinedBudget
    change recoveryBracket P.indices P.list.weight T w+recoveryBracket P.indices P.list.weight T wF+recoveryBracket P.indices P.list.weight T S.ψJets.formCost+recoveryBracket P.indices P.list.weight T u+recoveryBracket P.indices P.list.weight T v≤ENNReal.ofReal C at h
    exact (le_add_of_nonneg_left bot_le : _ ≤ (recoveryBracket P.indices P.list.weight T w+recoveryBracket P.indices P.list.weight T wF+recoveryBracket P.indices P.list.weight T S.ψJets.formCost)+(recoveryBracket P.indices P.list.weight T u+recoveryBracket P.indices P.list.weight T v)).trans (by rw [←add_assoc];exact h)
  have hWF:3*recoveryBracket P.indices P.list.weight T w+2*recoveryBracket P.indices P.list.weight T wF≤3*ENNReal.ofReal C:=by
    have hB:recoveryBracket P.indices P.list.weight T w+recoveryBracket P.indices P.list.weight T wF≤ENNReal.ofReal C:=
      (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans S.combinedBudget))
    exact ((add_le_add le_rfl (mul_le_mul' (by norm_num: (2:ℝ≥0∞)≤3) le_rfl)).trans_eq (by rw [←mul_add])).trans (mul_le_mul' le_rfl hB)
  have he : (3:ℝ≥0∞)*ENNReal.ofReal C+ENNReal.ofReal C=4*ENNReal.ofReal C:=by
    calc
      _ = 3*ENNReal.ofReal C+1*ENNReal.ofReal C:=by rw [one_mul]
      _ = _:=by rw [←add_mul];norm_num
  exact (add_le_add (add_le_add hFisher hWF) hM).trans_eq (by rw [add_assoc,he])

end YauGap.Recovery
