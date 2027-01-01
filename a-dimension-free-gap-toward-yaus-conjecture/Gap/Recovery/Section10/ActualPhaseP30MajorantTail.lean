module
public import Gap.Recovery.Section10.ActualPhaseP30OverlapMeasure
public import Gap.Recovery.ActualPhaseLocalizedJet
public import Gap.Endpoint.ResponseGradientProduct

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
theorem majorant_tail_overlap (ℓ:ℝ)(hℓ:0<ℓ)
    (U:Set (Amb (I k).dim))(hU:MeasurableSet U)
    (hOutside:∀ᵐ x∂weighted (I k).ρ,x∉U→
      |weightedH2Value (p k) (recoverySelectedMajorant I r p k) x|≤(ℓ/4)*|r.a k x|):
    let ν:=responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)
    recoveryBracket P.indices P.list.weight T (fun i t=>
      ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*
        (∫⁻x, ({x | |P.list.f i x|≤4 ∧ ℓ<
          ActualPhaseP18Data.localizedMajorValue (r:=r) (p:=p) (k:=k) i x}).indicator
          (fun x=>ENNReal.ofReal (D.F i (t,x))) x∂ν))≤
      (2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*ν U:=by
  intro ν
  have hνW:ν≪weighted (I k).ρ:=responseGradientLaw_ac_weighted (p k) _
  have hW:weighted (I k).ρ≪round (I k).dim:=withDensity_absolutelyContinuous _ _
  have hνR:=hνW.trans hW
  let _ : IsFiniteMeasure ν:=responseGradientLaw_isFinite (by have:=(I k).dim_ge;omega)
    (I k).pair (r.scale_pos k).le (r.smooth k).2.1
  have hSlice(i:ℕ)(t:ℝ):
      (∫⁻x, ({x | |P.list.f i x|≤4 ∧ ℓ<
          ActualPhaseP18Data.localizedMajorValue (r:=r) (p:=p) (k:=k) i x}).indicator
          (fun x=>ENNReal.ofReal (D.F i (t,x))) x∂ν)≤
      ∫⁻x,ENNReal.ofReal (D.F i (t,x))∂ν.restrict U:=by
    rw [←lintegral_indicator hU]
    apply lintegral_mono_ae
    have hEq:=hνR.ae_le (ActualPhaseP18Data.localizedMajor_ctx (P:=P) i t)
    filter_upwards [hνW.ae_le hOutside,hEq] with x hx he
    by_cases h:x∈U
    · rw [Set.indicator_of_mem h]
      exact Set.indicator_le_self' (fun _ _=>zero_le) _
    · rw [Set.indicator_of_notMem h]
      apply le_of_eq
      apply Set.indicator_of_notMem
      intro hBad
      have hNorm:|P.list.f i x|≤4:=hBad.1
      have hBig:=hBad.2
      rw [he] at hBig
      change ℓ<weightedH2Value (p k) (recoverySelectedMajorant I r p k) x/amplitudeLevel i at hBig
      change |(amplitudeLevel i)⁻¹ * r.a k x|≤4 at hNorm
      have ha:0<amplitudeLevel i:=amplitudeLevel_pos i
      rw [abs_mul,abs_of_pos (inv_pos.mpr ha),←div_eq_inv_mul] at hNorm
      have h1:|r.a k x|≤4*amplitudeLevel i:=(div_le_iff₀ ha).mp hNorm
      have h2:weightedH2Value (p k) (recoverySelectedMajorant I r p k) x≤ℓ*amplitudeLevel i:=by
        calc
          _≤|weightedH2Value (p k) (recoverySelectedMajorant I r p k) x|:=le_abs_self _
          _≤(ℓ/4)*|r.a k x|:=hx h
          _≤(ℓ/4)*(4*amplitudeLevel i):=mul_le_mul_of_nonneg_left h1 (by positivity)
          _=ℓ*amplitudeLevel i:=by ring
      exact (not_lt_of_ge h2) ((lt_div_iff₀ ha).mp hBig)
  have hB:=D.sec10Marker_overlap_measure (ν.restrict U) ((Measure.restrict_le_self).absolutelyContinuous.trans hνR)
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hB
  refine le_trans ?_ hB
  unfold recoveryBracket
  exact Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (lintegral_mono fun t=>mul_le_mul' le_rfl (hSlice i t))

end ActualPhaseSecondMarkerData
end YauGap.Recovery
