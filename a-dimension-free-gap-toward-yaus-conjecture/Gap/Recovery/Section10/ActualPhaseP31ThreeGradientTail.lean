module
public import Gap.Recovery.Section10.ActualPhaseP31MarkerGradientCosts
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 1400000 in
theorem actual_phase_P31_three_gradients
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀k ℓ l,(Q.row k).O.N ℓ≤l→(Q.row k).O.up ℓ l=0∧(Q.row k).O.un ℓ l=0)
    (hL:LipschitzWith L dyadicAmplitudeCutoff)
    {C:ℝ}(hC:0≤C)(ℓ:ℕ)(hℓ:0<ℓ):
    ∃ K₁≥0,∀k,{δ:ℝ}→∀(hδ:0<δ)(S:ActualPhaseP18Data (Q.row k) δ C hδ),
      let l:=k+Q.offset;let P:=Q.row k;let n:=(I l).dim;let s:=r.s l
      ENNReal.ofReal s*recoveryBracket P.indices P.list.weight (T l)
        (fun i t=>∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 0 i t x‖^2)∂round n)≤ENNReal.ofReal K₁ ∧
      (∀q:Fin 3,q≠0→ENNReal.ofReal s*(∑i∈P.indices,P.list.weight i*
        (∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ q i 0 x‖^2)∂round n))≤ENNReal.ofReal K₁):=by
  let K₁:=max C (800*commonOrderCostBound L ℓ)
  refine ⟨K₁,hC.trans (le_max_left _ _),?_⟩
  intro k δ hδ S l P n s
  refine ⟨(actual_P31_dynamic_marker_gradient_cost S ℓ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),?_⟩
  intro q hq
  have hε:0<(coefficientOrderParameters L ℓ).ε/2:=half_pos (coefficientOrderParameters L ℓ).ε_pos
  have hS:=P.O.signed_norm_budget hℓ (hZero k ℓ) (Q.hNorm k) hL P.indices
  have hS':(∑i∈P.indices,(amplitudeLevel i)^2*((P.O.signedInput ℓ i).norm (I l).pair (r.scale_pos l).le)^2)≤800*commonOrderCostBound L ℓ:=
    hS.trans (by linarith only [(commonOrderCostBound_pos L ℓ).le])
  have hT:=P.O.tail_norm_budget hℓ (hZero k ℓ) (Q.hNorm k) hL P.indices
  fin_cases q
  · exact (hq rfl).elim
  · exact (show ENNReal.ofReal s*(∑i∈P.indices,P.list.weight i*
      (∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 1 i 0 x‖^2)∂round n))≤ENNReal.ofReal (800*commonOrderCostBound L ℓ) by
        simpa [phaseP31WedgeMarker,CommonOrderObstacleFamily.signedDomain] using
          (actual_P31_fixed_input_gradient_cost (P:=P) hε (P.O.signedInput ℓ) hS')).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · exact (show ENNReal.ofReal s*(∑i∈P.indices,P.list.weight i*
      (∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 2 i 0 x‖^2)∂round n))≤ENNReal.ofReal (800*commonOrderCostBound L ℓ) by
        simpa [phaseP31WedgeMarker,CommonOrderObstacleFamily.tailDomain] using
          (actual_P31_fixed_input_gradient_cost (P:=P) hε (P.O.tailInput ℓ) hT)).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
end YauGap.Recovery
