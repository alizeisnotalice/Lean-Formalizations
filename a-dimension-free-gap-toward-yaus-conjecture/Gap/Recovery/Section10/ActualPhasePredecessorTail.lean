module
public import Gap.Recovery.Section10.ActualPhasePredecessorVanishing
public import Gap.Recovery.ActualRecoverySelectedTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pgrad Ptens Pvol V D B₀ E:ℝ}

/-- Same selected tail, exact support-weighted normalized corrected
and normal charge terms vanish; curvature uses T→0 and true volume.
All original amplitudes, rows, and physical graph remain fixed. -/
theorem selected_phase_predecessor_occupied_vanish
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pgrad Ptens Pvol V D B₀ E):
    let Z k:=let P:=Q.row k;let l:=k+Q.offset;let n:=(I l).dim
      ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x in P.phaseSupportBand i t,
        ENNReal.ofReal (‖roundGraphCorrectedTensor (I l).A (I l).pair.2.1.continuous (r.s l) (P.phasePredecessor i) x‖^2)∂round n)
    let N k:=let P:=Q.row k;let l:=k+Q.offset;let n:=(I l).dim
      ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x in P.phaseSupportBand i t,
        ENNReal.ofReal (((I l).ρ x*P.list.f i x)^2*(1-hsSq (complement (I l).A x)))∂round n)
    let Y k:=let P:=Q.row k;let l:=k+Q.offset;let n:=(I l).dim
      ENNReal.ofReal (r.s l*T l)*recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x in P.phaseSupportBand i t,
        ENNReal.ofReal (‖roundH2Gradient (P.phasePredecessor i) x‖^2)∂round n)
    Tendsto Z atTop (𝓝 0)∧Tendsto N atTop (𝓝 0)∧Tendsto Y atTop (𝓝 0):=by
  intro Z N Y
  let W:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
  obtain ⟨hZ,hN⟩:=phase_predecessor_global_vanish I r
  have hZ':Tendsto (fun k=>ENNReal.ofReal W*(ENNReal.ofReal ((r.s (k+Q.offset))⁻¹)*
      ∫⁻x,ENNReal.ofReal (hsSq (correctedTensor (I (k+Q.offset)).ρ (I (k+Q.offset)).A
        (r.s (k+Q.offset)) (r.y (k+Q.offset)) (r.a (k+Q.offset)) x))∂round (I (k+Q.offset)).dim)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero] using ENNReal.Tendsto.const_mul (hZ.comp (tendsto_add_atTop_nat Q.offset)) (Or.inr ENNReal.ofReal_ne_top)
  have hN':Tendsto (fun k=>ENNReal.ofReal W*(ENNReal.ofReal ((r.s (k+Q.offset))⁻¹)*
      ∫⁻x,ENNReal.ofReal (((I (k+Q.offset)).ρ x*r.a (k+Q.offset) x)^2*(1-hsSq (complement (I (k+Q.offset)).A x)))∂round (I (k+Q.offset)).dim)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero] using ENNReal.Tendsto.const_mul (hN.comp (tendsto_add_atTop_nat Q.offset)) (Or.inr ENNReal.ofReal_ne_top)
  have hB:0≤B:=by
    have h:=r.mass_bound 0
    have h0 := massSq_nonneg (weighted (I 0).ρ) (r.y 0)
    have h1 := massSq_nonneg (weighted (I 0).ρ) (r.a 0)
    have h2 := massSq_nonneg (weighted (I 0).ρ) (r.b 0)
    have h3 := massSq_nonneg (weighted (I 0).ρ) (r.c₂ 0)
    exact (by linarith:0≤massSq (weighted (I 0).ρ) (r.y 0)+massSq (weighted (I 0).ρ) (r.a 0)+massSq (weighted (I 0).ρ) (r.b 0)+massSq (weighted (I 0).ρ) (r.c₂ 0)).trans h
  have hY':Tendsto (fun k=>ENNReal.ofReal (W*B)*ENNReal.ofReal (T (k+Q.offset))) atTop (𝓝 0):=by
    have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Q.hTL.comp (tendsto_add_atTop_nat Q.offset))
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
  refine ⟨?_,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ' (fun _=>bot_le)
    intro k
    have h:=((Q.row k).phase_predecessor_occupied_costs (fun i hi=>(Q.normal k i hi).hU)).1
    exact (mul_le_mul' le_rfl h).trans_eq (by dsimp [W]; rw [show (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48) = (Real.log (128*2^52)/48+Real.log 128*8) by rw [mul_comm (2^52:ℝ) 128]; ring]; ac_rfl)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hN' (fun _=>bot_le)
    intro k
    have h:=((Q.row k).phase_predecessor_occupied_costs (fun i hi=>(Q.normal k i hi).hU)).2.2
    exact (mul_le_mul' le_rfl h).trans_eq (by dsimp [W]; rw [show (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48) = (Real.log (128*2^52)/48+Real.log 128*8) by rw [mul_comm (2^52:ℝ) 128]; ring]; ac_rfl)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hY' (fun _=>bot_le)
    intro k
    let l:=k+Q.offset
    have h:=((Q.row k).phase_predecessor_occupied_costs (fun i hi=>(Q.normal k i hi).hU)).2.1
    have hV:=selected_y_volume_gradient_le I r l
    have hl:(∫⁻x,ENNReal.ofReal (‖gradS (r.y l) x‖^2)∂round (I l).dim)=ENNReal.ofReal (∫x,‖gradS (r.y l) x‖^2∂round (I l).dim):=by
      symm
      exact ofReal_integral_eq_lintegral_ofReal (f:=fun x=>‖gradS (r.y l) x‖^2) ((isotropic_round_stress (zero_lt_two.trans_le (I l).dim_ge)).integrable ((contDiff_gradS (r.smooth l).1).continuous.norm.pow 2)) (Eventually.of_forall fun _=>sq_nonneg _)
    have hW:0≤W:=by unfold W;positivity
    have hCalc:ENNReal.ofReal (r.s l*T l)*(ENNReal.ofReal W*(∫⁻x,ENNReal.ofReal (‖gradS (r.y l) x‖^2)∂round (I l).dim))≤
      ENNReal.ofReal (W*B)*ENNReal.ofReal (T l):=by
      rw [hl,←ENNReal.ofReal_mul hW,←ENNReal.ofReal_mul (mul_nonneg (r.scale_pos l).le (Q.hT k).1.le),
        ←ENNReal.ofReal_mul (mul_nonneg hW hB)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_le_mul_of_nonneg_left hV (mul_nonneg hW (Q.hT k).1.le)]
    exact (mul_le_mul' le_rfl h).trans hCalc

end YauGap.Recovery
