module
public import Gap.Recovery.ActualPhaseLocalizedJet
public import Gap.Recovery.ActualPhaseStationaryIntegrated
public import Gap.Recovery.ActualPhaseDefectFields
public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)
def localizedJointCutoff (i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=(P.sec10w i t x+S.second.F i (t,x))/2
theorem localizedJointCutoff_measurable (i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.localizedJointCutoff i)):=by
  exact (((activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)).add (S.second.fields i hi).1).div_const 2

/-- The original combined overlap of F+w, integrated against an arbitrary
stationary physical vector. The dyadic amplitude square cancels the
true normalized differential exactly, without a density estimate of
the set where the regularized cutoff is merely nonzero. -/
theorem localized_stationary_overlap (v:Amb (I k).dim→Amb (I k).dim)(hv:Measurable v):
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal ((S.localizedJointCutoff i t x)^2*
        ⟪(I k).A x ((amplitudeLevel i)⁻¹ • v x),(amplitudeLevel i)⁻¹ • v x⟫_ℝ)∂weighted (I k).ρ)≤
      ENNReal.ofReal phaseExteriorOverlapBound *
      (∫⁻ x,ENNReal.ofReal ⟪(I k).A x (v x),v x⟫_ℝ ∂weighted (I k).ρ):=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hO:∀ᵐx∂τ,(∑i∈P.indices,∫⁻t,ENNReal.ofReal ((S.localizedJointCutoff i t x)^2)∂logTime T)≤
      ENNReal.ofReal phaseExteriorOverlapBound:=by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [S.second.overlap] with x hx
    refine (Finset.sum_le_sum fun i hi=>lintegral_mono fun t=>?_).trans (hx.trans ?_)
    · apply ENNReal.ofReal_le_ofReal
      have hw: P.sec10w i t x∈Icc 0 1:=activationWeight_le_one K _
      have hF: S.second.F i (t,x)∈Icc 0 1:=(S.second.fields i hi).2.2.2.2.1 _
      have hJ:(P.sec10w i t x+S.second.F i (t,x))/2∈Icc (0:ℝ) 1:=⟨by linarith only [hw.1,hF.1],by linarith only [hw.2,hF.2]⟩
      have hs:=mul_nonneg hJ.1 (sub_nonneg.mpr hJ.2)
      change ((P.sec10w i t x+S.second.F i (t,x))/2)^2≤P.sec10w i t x+S.second.F i (t,x)
      nlinarith only [hs,hJ.1]
    · unfold phaseExteriorOverlapBound
      rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hWeight:P.list.weight=(fun i=>ENNReal.ofReal ((amplitudeLevel i)^2)):=by
    funext i
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  rw [hWeight]
  exact phase_stationary_integrated τ P.indices T (I k).A v (I k).pair.2.1.continuous.measurable hv
    S.localizedJointCutoff (fun i hi=>S.localizedJointCutoff_measurable i hi) hO

end ActualPhaseP18Data
end YauGap.Recovery
