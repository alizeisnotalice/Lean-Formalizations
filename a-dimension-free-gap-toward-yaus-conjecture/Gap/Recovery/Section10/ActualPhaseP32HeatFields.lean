module
public import Gap.Recovery.Section10.ActualPhaseMovementBracket
public import Gap.Recovery.Section10.ActualPhaseP32HeatRow
public import Gap.Recovery.Section10.PhaseSignedHeatLaw
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace RecoveryRetainedSelection
variable (P)
def phasePairStart (_P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) (q:PhasePairSample (I k).dim):ℕ×(ℝ×Amb (I k).dim):=(q.1,q.2.1,q.2.2.1)
def phasePairEnd (_P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) (q:PhasePairSample (I k).dim):ℕ×(ℝ×Amb (I k).dim):=(q.1,q.2.1,q.2.2.2)
theorem phasePairStart_measurable:Measurable (P.phasePairStart):=measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
theorem phasePairEnd_measurable:Measurable (P.phasePairEnd):=measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
def phasePairDifference (q:PhasePairSample (I k).dim):ℝ:=P.list.f q.1 q.2.2.2-P.list.f q.1 q.2.2.1
theorem phasePairDifference_measurable:Measurable P.phasePairDifference:=by
  apply measurable_from_prod_countable_right
  intro i
  exact ((P.list.f_smooth i).continuous.measurable.comp measurable_snd.snd).sub
    ((P.list.f_smooth i).continuous.measurable.comp measurable_snd.fst)
def phaseActivationField (freq:ℝ)(q:PhasePairSample (I k).dim):ℝ:=
  P.sec10U (P.phasePairStart q)*(1-Real.cos (freq*P.phasePairDifference q))
theorem phaseActivationField_measurable (freq:ℝ):Measurable (P.phaseActivationField freq):=
  (P.sec10U_measurable.comp P.phasePairStart_measurable).mul
    (measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_const.mul P.phasePairDifference_measurable)))
theorem phaseActivationField_bounds (freq:ℝ)(q:PhasePairSample (I k).dim):
    P.phaseActivationField freq q∈Icc (0:ℝ) 2:=by
  have hu:0≤P.sec10U (P.phasePairStart q):=risingCutoff_nonneg _ _ _
  have hu':P.sec10U (P.phasePairStart q)≤1:=risingCutoff_le_one _ _ _
  have hc:0≤1-Real.cos (freq*P.phasePairDifference q):=sub_nonneg.mpr (Real.cos_le_one _)
  exact ⟨mul_nonneg hu hc, by unfold phaseActivationField; nlinarith only [hu,hu',hc,Real.neg_one_le_cos (freq*P.phasePairDifference q),mul_nonneg (sub_nonneg.mpr hu') hc]⟩
end RecoveryRetainedSelection

namespace ActualPhaseSecondMarkerData
variable (D:ActualPhaseSecondMarkerData P δ C hδ)
def phaseMarkerField (ψ:ℝ→ℝ)(freq:ℝ)(q:RecoveryRetainedSelection.PhasePairSample (I k).dim):ℝ:=
  D.displacementMarkerOnArea ψ (P.phasePairStart q)-
    D.displacementMarkerOnArea ψ (P.phasePairEnd q)*Real.cos (freq*P.phasePairDifference q)
theorem phaseMarkerField_measurable {ψ:ℝ→ℝ}(hψ:Measurable ψ)(freq:ℝ):
    Measurable (D.phaseMarkerField ψ freq):=
  ((D.displacementMarkerOnArea_measurable hψ).comp P.phasePairStart_measurable).sub
    (((D.displacementMarkerOnArea_measurable hψ).comp P.phasePairEnd_measurable).mul
      (Real.continuous_cos.measurable.comp (measurable_const.mul P.phasePairDifference_measurable)))
theorem phaseMarkerField_bound {ψ:ℝ→ℝ}(hψB:∀v,ψ v∈Icc 0 1)(freq:ℝ)
    (q:RecoveryRetainedSelection.PhasePairSample (I k).dim):
    |D.phaseMarkerField ψ freq q|≤2:=by
  unfold phaseMarkerField
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (D.displacementMarkerOnArea_between hψB _).1,
    abs_of_nonneg (D.displacementMarkerOnArea_between hψB _).1]
  have hy:0≤D.displacementMarkerOnArea ψ (P.phasePairEnd q):=(D.displacementMarkerOnArea_between hψB _).1
  calc
    _ ≤ D.displacementMarkerOnArea ψ (P.phasePairStart q)+D.displacementMarkerOnArea ψ (P.phasePairEnd q)*1:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hy)
    _ ≤ 2:=by linarith only [(D.displacementMarkerOnArea_between hψB (P.phasePairStart q)).2,
      (D.displacementMarkerOnArea_between hψB (P.phasePairEnd q)).2]
end ActualPhaseSecondMarkerData
end YauGap.Recovery
