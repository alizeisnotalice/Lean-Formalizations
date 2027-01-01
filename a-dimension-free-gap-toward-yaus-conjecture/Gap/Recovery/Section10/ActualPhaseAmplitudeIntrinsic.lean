module
public import Gap.Recovery.Section10.ActualPhasePredecessorOccupancy
public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
namespace RecoveryRetainedSelection

/-- The actual normalized amplitude intrinsic derivative under the
paper's common occupancy. No uncontrolled density comparison enters. -/
theorem phase_amplitude_intrinsic_occupied (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
    (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4):
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x in P.phaseSupportBand i t,
      ENNReal.ofReal ⟪(I k).A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ∂weighted (I k).ρ)≤
      ENNReal.ofReal (3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48))*ENNReal.ofReal 4:=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let A:=(I k).A
  let D:Amb n→ℝ≥0∞:=fun x=>ENNReal.ofReal ⟪A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ
  have hD:Measurable D:=(((continuous_fst.clm_apply continuous_snd).comp
      ((I k).pair.2.1.continuous.prodMk (contDiff_gradS (r.smooth k).2.1).continuous)).inner
        (contDiff_gradS (r.smooth k).2.1).continuous).measurable.ennreal_ofReal
  have hOcc:=P.phase_normalized_density_occupancy hTU τ (I k).pair.2.2.1.2.1 hD
  apply le_trans _ (hOcc.trans (mul_le_mul' le_rfl ?_))
  · apply recoveryBracket_mono_ae
    intro i hi;filter_upwards [] with t
    apply lintegral_mono
    intro x
    have he:gradS (P.list.f i) x=(amplitudeLevel i)⁻¹ • gradS (r.a k) x:=by
      change gradS ((amplitudeLevel i)⁻¹ • r.a k) x=_
      rw [gradS_smul _ (r.smooth k).2.1,Pi.smul_apply]
    change ENNReal.ofReal ⟪A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ≤ENNReal.ofReal (((amplitudeLevel i)⁻¹)^2)*D x
    rw [he,map_smul,real_inner_smul_left,real_inner_smul_right]
    change ENNReal.ofReal ((amplitudeLevel i)⁻¹*((amplitudeLevel i)⁻¹*⟪A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ))≤_
    rw [show (amplitudeLevel i)⁻¹*((amplitudeLevel i)⁻¹*⟪A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ)=
      ((amplitudeLevel i)⁻¹)^2*⟪A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ by ring,ENNReal.ofReal_mul (sq_nonneg _)]
  · exact (recovery_smooth_graph_intrinsic_cost (p:=p k) (pair:=(I k).pair)
      (zero_lt_two.trans_le (I k).dim_ge) (r.scale_pos k) _ (r.smooth k).2.1).trans (ENNReal.ofReal_le_ofReal hNorm)

end RecoveryRetainedSelection
end YauGap.Recovery
