module
public import Gap.Recovery.Section10.ActualPhaseP30DifferenceBound
public import Gap.Recovery.Section10.ActualPhaseScaledBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)
theorem localizedHD_borel {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ)(i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.localizedHD φ ℓ i)):=by
  have he:S.localizedHD φ ℓ i=(fun t x=>S.second.displacementMarkerGradient φ i t x-S.second.phaseDifferenceD φ ℓ i t x):=by
    funext t x
    have h:=S.phase_P30_derivative_difference hφ ℓ i t x
    change S.second.displacementMarkerGradient φ i t x-S.localizedHD φ ℓ i t x=S.second.phaseDifferenceD φ ℓ i t x at h
    rw [←h]
    abel
  rw [he]
  exact (S.second.displacementMarkerGradient_measurable hφ i hi).sub (S.second.phaseDifferenceD_measurable hφ ℓ i hi)
end ActualPhaseP18Data
end YauGap.Recovery
