module
public import Gap.Recovery.Section10.ActualPhaseP30CombinedFisher
public import Gap.Recovery.Section10.PhaseBracketThree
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
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
def phaseFisherBracket (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim):ℝ≥0∞:=
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,
      ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (u i t) x)∂weighted (I k).ρ)
set_option maxHeartbeats 1500000 in
theorem phaseDifferenceD_fisher_budget {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ):
    S.phaseFisherBracket (S.phaseDifferenceD φ ℓ)≤
      3*(S.phaseFisherBracket (S.phaseChiD φ ℓ)+S.phaseFisherBracket (S.phaseThetaD φ ℓ)+
        S.phaseFisherBracket (S.phaseRemovedD φ ℓ)):=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let F (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim) i t x:=
    ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (u i t) x)
  let A:=F (S.phaseChiD φ ℓ)
  let B:=F (S.phaseThetaD φ ℓ)
  let D:=F (S.phaseRemovedD φ ℓ)
  have hM(u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(i:ℕ)(hi:i∈P.indices)
      (hu:Measurable (Function.uncurry (u i))):Measurable (Function.uncurry (F u i)):=by
    have hAp:Continuous (fun z:End (I k).dim×Amb (I k).dim=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
    have ha:Measurable (fun z:ℝ×Amb (I k).dim=>(I k).A z.2 (u i z.1 z.2)):=
      hAp.measurable.comp (((I k).pair.2.1.continuous.measurable.comp measurable_snd).prodMk hu)
    exact ((ha.inner hu).div (S.enlarged_value_measurable i hi)).ennreal_ofReal
  have hA(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (A i)):=hM _ i hi (S.phase_P30_component_measurable hφ ℓ i hi).1
  have hB(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (B i)):=hM _ i hi (S.phase_P30_component_measurable hφ ℓ i hi).2.1
  have hD(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (D i)):=hM _ i hi (S.phase_P30_component_measurable hφ ℓ i hi).2.2
  unfold phaseFisherBracket
  refine recoveryBracket_three τ P.indices P.list.weight T A B D (F (S.phaseDifferenceD φ ℓ)) hA hB hD ?_
  intro i hi t
  filter_upwards [S.phaseDifferenceD_fisher_point φ ℓ i t,(I k).pair.2.2.1.2.2.2.1] with x hx hAx
  refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
  have hV:0≤S.enlargedValue i t x:=by unfold enlargedValue;rw [←P.phasePsiRoot_sq];positivity
  have h1:0≤weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseChiD φ ℓ i t) x:=div_nonneg (hAx.2.2.1 _) hV
  have h2:0≤weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseThetaD φ ℓ i t) x:=div_nonneg (hAx.2.2.1 _) hV
  have h3:0≤weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseRemovedD φ ℓ i t) x:=div_nonneg (hAx.2.2.1 _) hV
  rw [ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_add (add_nonneg h1 h2) h3,ENNReal.ofReal_add h1 h2]
  norm_num
  rfl
end ActualPhaseSecondMarkerData
end YauGap.Recovery
