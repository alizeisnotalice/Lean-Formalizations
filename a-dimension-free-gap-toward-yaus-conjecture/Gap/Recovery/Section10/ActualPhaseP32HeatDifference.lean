module
public import Gap.Recovery.Section10.ActualPhaseP32HeatMarginal
public import Gap.Recovery.Section10.ActualSecondMarkerError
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
def phaseInitialError (ψ:ℝ→ℝ)(q:ℕ×(ℝ×Amb (I k).dim)):ℝ:=
  |D.displacementMarkerOnArea ψ q-P.sec10U q|
theorem phaseInitialError_measurable {ψ:ℝ→ℝ}(hψ:Measurable ψ):Measurable (D.phaseInitialError ψ):=
  continuous_abs.measurable.comp ((D.displacementMarkerOnArea_measurable hψ).sub P.sec10U_measurable)
theorem phaseHeatDifference_bound (ψ:ℝ→ℝ)(freq:ℝ)(q:RecoveryRetainedSelection.PhasePairSample (I k).dim):
    |D.phaseMarkerField ψ freq q-P.phaseActivationField freq q|≤
       |D.displacementMarkerDifference ψ q|+2*D.phaseInitialError ψ (P.phasePairStart q):=by
  unfold phaseMarkerField RecoveryRetainedSelection.phaseActivationField phaseInitialError displacementMarkerDifference
  let a:=D.displacementMarkerOnArea ψ (P.phasePairStart q)
  let b:=D.displacementMarkerOnArea ψ (P.phasePairEnd q)
  let u:=P.sec10U (P.phasePairStart q)
  let cc:=Real.cos (freq*P.phasePairDifference q)
  change |a-b*cc-u*(1-cc)|≤|b-a|+2*|a-u|
  rw [show a-b*cc-u*(1-cc)=(a-b)*cc+(a-u)*(1-cc) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm a b]
  have hc:|cc|≤1:=Real.abs_cos_le_one _
  have hcc:|1-cc|≤2:=by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith only [Real.neg_one_le_cos (freq*P.phasePairDifference q)]
  rw [show 2*|a-u|=|a-u| * 2 by ring]
  simpa only [mul_one] using add_le_add
    (mul_le_mul_of_nonneg_left hc (abs_nonneg (b-a)))
    (mul_le_mul_of_nonneg_left hcc (abs_nonneg (a-u)))

end ActualPhaseSecondMarkerData
end YauGap.Recovery
