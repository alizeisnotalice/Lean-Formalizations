module
public import Gap.Recovery.Section10.ActualPhaseP31FiniteWedgeCost
public import Gap.Recovery.Section10.PhaseDyadicWedgeLiminf
public import Gap.Recovery.Section10.PhaseBracketLiminf
public import Gap.Recovery.Section10.ActualPhaseP29Scaled
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

set_option maxHeartbeats 1600000 in
theorem actual_phase_P31_wedge_limit {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    {h:ℝ}(hh:0<h)
    (Y:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(hY:∀i∈P.indices,Measurable (Function.uncurry (Y i)))
    {D:ℝ≥0∞}
    (hB:∀m:ℕ,recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (‖bivector (Y i t x) (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
        heatApply (kernel (I k).dim) v (fun z=>(I k).ρ z*phaseOscillating (P:=P) φ i t z) y) x)‖^2)∂round (I k).dim)≤D):
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (‖bivector (Y i t x) (roundH2Gradient (phaseUnscaledGraph (P:=P) hφ hφB h i t) x)‖^2)∂round (I k).dim)≤D:=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let g:=phaseOscillating (P:=P) φ
  let U i t:=roundH2Gradient (phaseUnscaledGraph (P:=P) hφ hφB h i t)
  let F m i t:=∫⁻x,ENNReal.ofReal
    (‖bivector (Y i t x) (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
      heatApply (kernel n) v (fun z=>(I k).ρ z*g i t z) y) x)‖^2)∂round n
  let Hcost i t:=∫⁻x,ENNReal.ofReal (‖bivector (Y i t x) (U i t x)‖^2)∂round n
  have hMeas(m i:ℕ)(hi:i∈P.indices):∃ Z:ℝ→ℝ≥0∞,Measurable Z∧∀t>0,Z t=F m i t:=
    phase_finite_wedge_cost_measurable (P:=P) hφ hφB h hh m i (Y i) (hY i hi)
  classical
  let Z(m i:ℕ):ℝ→ℝ≥0∞:=if hi:i∈P.indices then Classical.choose (hMeas m i hi) else fun _=>0
  have hZ(m i:ℕ):Measurable (Z m i):=by
    by_cases hi:i∈P.indices
    · unfold Z;rw [dif_pos hi];exact (Classical.choose_spec (hMeas m i hi)).1
    · unfold Z;rw [dif_neg hi];exact measurable_const
  have hZE(m i:ℕ)(hi:i∈P.indices)(t:ℝ)(ht:0<t):Z m i t=F m i t:=by
    unfold Z;rw [dif_pos hi]
    exact (Classical.choose_spec (hMeas m i hi)).2 t ht
  have hZB(m:ℕ):recoveryBracket P.indices P.list.weight T (Z m)≤D:=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=F m) ?_).trans (hB m)
    intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    rw [hZE m i hi t ht.1]
  have hLim(i:ℕ)(hi:i∈P.indices):∀ᵐt∂logTime T,Hcost i t≤liminf (fun m=>Z m i t) atTop:=by
    filter_upwards [Comparison.ae_time T] with t ht
    simp_rw [hZE _ i hi t ht.1]
    have hF:=selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t
    have h:=phase_dyadic_wedge_liminf hn hF (Y:=Y i t) (Measurable.of_uncurry_left (hY i hi)) hh ht.1
    unfold Hcost U
    rw [phaseUnscaledGraph_pos (P:=P) hφ hφB (mul_pos hh ht.1).le]
    exact h
  exact phase_recoveryBracket_liminf P.indices P.list.weight T hZ hLim hZB
end YauGap.Recovery
