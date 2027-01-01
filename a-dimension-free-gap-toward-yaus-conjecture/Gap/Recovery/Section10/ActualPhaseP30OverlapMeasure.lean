module
public import Gap.Recovery.Section10.ActualPhaseP30MajorantException
public import Gap.Recovery.Section10.ActualPhaseMarkerDerivativeBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseSecondMarkerData
variable (D:ActualPhaseSecondMarkerData P δ C hδ)

set_option maxHeartbeats 1500000 in
theorem sec10Marker_overlap_measure (μ:Measure (Amb (I k).dim))[SFinite μ]
    (hμ:μ≪round (I k).dim):
    recoveryBracket P.indices P.list.weight T (fun i t=>
      ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*(∫⁻x,ENNReal.ofReal (D.F i (t,x))∂μ))≤
      (2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*μ univ:=by
  let n:=(I k).dim
  let F i (z:ℝ×Amb n):=ENNReal.ofReal (D.F i z)
  let H:=2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48))
  let _ : SFinite (logTime T):=by unfold logTime;infer_instance
  have hF(i:ℕ)(hi:i∈P.indices):Measurable (F i):=(D.fields i hi).1.ennreal_ofReal
  have hCost(i:ℕ)(hi:i∈P.indices):
      P.list.weight i*(∫⁻t,ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*(∫⁻x,F i (t,x)∂μ)∂logTime T)=
        ∫⁻x,∫⁻t,F i (t,x)∂logTime T∂μ:=by
    rw [lintegral_const_mul _ (hF i hi).lintegral_prod_right',←mul_assoc]
    have hWeight:P.list.weight i*ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)=1:=by
      change ENNReal.ofReal (amplitudeLevel i)^2*ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)=1
      rw [←ENNReal.ofReal_pow (amplitudeLevel_pos i).le,←ENNReal.ofReal_mul (sq_nonneg _),
        ←mul_pow,mul_inv_cancel₀ (amplitudeLevel_pos i).ne',one_pow,ENNReal.ofReal_one]
    rw [hWeight,one_mul,lintegral_lintegral_swap (hF i hi).aemeasurable]
  unfold recoveryBracket
  rw [Finset.sum_congr rfl hCost,←lintegral_finsetSum _ (fun i hi=>(hF i hi).lintegral_prod_left')]
  refine (lintegral_mono_ae (g:=fun _=>H) ?_).trans_eq ?_
  · filter_upwards [hμ.ae_le D.overlap] with x hx
    have hS:(∑i∈P.indices,∫⁻t,F i (t,x)∂logTime T)≤H:=by
      refine (Finset.sum_le_sum fun i hi=>lintegral_mono fun t=>ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (activationWeight_le_one K (P.ctx i t x)).1)).trans hx
    exact hS
  · rw [lintegral_const]
end ActualPhaseSecondMarkerData
end YauGap.Recovery
