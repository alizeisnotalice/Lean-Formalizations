module
public import Gap.Recovery.ActualPhaseP28AngleMajorantBracket
public import Gap.Recovery.Section10.ActualPhasePredecessorTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 2500000 in
/-- Original P27 on the same selected tail: s⁻¹[I_{bt}(V,V)]≤G H^.245+o(1).
The vanishing term is uniform in H, δ≤H^.49, all actual P18 data, and
arbitrary fractions b_i(t)∈(0,H]. -/
theorem actual_phase_P28_angle_majorant_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ A>0,∃ G≥0,∀ ε>0,∀ᶠ k in atTop,
      ∀ {H δ:ℝ}(hH:H∈Ioc 0 1)(hδ:0<δ)(hδH:δ≤H^(49/100:ℝ))(hSmall:2*A*H^(49/100:ℝ)≤1)
      (S:ActualPhaseP18Data (Q.row k) δ C hδ),
      let l:=k+Q.offset
      let n:=(I l).dim
      let hn:0<n:=zero_lt_two.trans_le (I l).dim_ge
      ∃ G₀:ℕ→ℝ→ℝ≥0∞,(∀i∈(Q.row k).indices,Measurable (G₀ i))∧
      (∀i∈(Q.row k).indices,∀t∈Ioc 0 (T l),∀b∈Ioc 0 H,
        ENNReal.ofReal ((r.s l)⁻¹*RoundNormal.angularI n hn (I l).ρ (I l).A (b*t)
          (S.second.enlargedValue i t∘radial n) (S.second.enlargedValue i t∘radial n))≤G₀ i t)∧
      recoveryBracket (Q.row k).indices (Q.row k).list.weight (T l) G₀≤
      ENNReal.ofReal (G*H^(49/200:ℝ))+ENNReal.ofReal ε:=by
  obtain ⟨A,hA,U,hU,hB⟩:=selected_actual_P28_angle_majorant_bracket L j hj c hc hK
  let v:=c j*(1/4:ℝ)^4
  let W:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
  let F:=(2/v)*(10*C)+(2*4^2/v)*(W*4)
  let G:=U*(F+4*C)
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  have hW:0≤W:=by unfold W;positivity
  have hF:0≤F:=by unfold F;positivity
  have hG:0≤G:=by unfold G;positivity
  refine ⟨A,hA,G,hG,?_⟩
  intro ε hε
  let Z k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T l) (p27ZL (P:=P))
  let N k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T l) (p27NL (P:=P))
  let Y k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal (r.s l*T l)*recoveryBracket P.indices P.list.weight (T l) (p27YL (P:=P))
  have hZY:=selected_phase_predecessor_occupied_vanish Q
  have hZ:Tendsto Z atTop (𝓝 0):=hZY.1
  have hN:Tendsto N atTop (𝓝 0):=hZY.2.1
  have hY:Tendsto Y atTop (𝓝 0):=hZY.2.2
  have hL:Tendsto (fun k=>ENNReal.ofReal U*(Z k+N k+Y k)) atTop (𝓝 0):=by
    have hSum:Tendsto (fun k=>Z k+N k+Y k) atTop (𝓝 0):=by simpa only [add_zero] using (hZ.add hN).add hY
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hSum (Or.inr ENNReal.ofReal_ne_top)
  have he:∀ᶠ k in atTop,ENNReal.ofReal U*(Z k+N k+Y k)<ENNReal.ofReal ε:=
    (tendsto_order.1 hL).2 _ (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [he] with k hk
  intro H δ hH hδ hδH hSmall S l n hn
  have hδ₁:δ≤1:=hδH.trans (Real.rpow_le_one hH.1.le hH.2 (by norm_num))
  obtain ⟨G₀,hGm,hRow,h⟩:=hB I r p Nmin (Q.hJ k) (Q.row k) (Q.wide k) (Q.normal k)
    ((Q.hT k).2.trans (by norm_num)) (fun i hi=>(Q.normal k i hi).hU) (Q.hNorm k) hδ₁ hC S hH.2 hδH hSmall
  refine ⟨G₀,hGm,hRow,h.trans ?_⟩
  change ENNReal.ofReal U*(Z k+N k+Y k+ENNReal.ofReal (H^(49/200:ℝ))*(ENNReal.ofReal F+4*ENNReal.ofReal C))≤_
  rw [mul_add,show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num,
    ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_add hF (mul_nonneg (by norm_num) hC),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hH.1.le _),←ENNReal.ofReal_mul hU]
  rw [show U*(H^(49/200:ℝ)*(F+4*C))=G*H^(49/200:ℝ) by unfold G;ring,add_comm]
  exact add_le_add le_rfl hk.le

end YauGap.Recovery
