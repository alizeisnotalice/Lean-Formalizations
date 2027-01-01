module
public import Gap.Recovery.Section10.ActualPhasePredecessor
public import Gap.Endpoint.CommonEnergyOccupancy
public import Gap.Recovery.RecoveryBracket

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
namespace RecoveryRetainedSelection

def phaseSupportBand (i:ℕ)(t:ℝ):Set (Amb (I k).dim):=
  {x|r.a k x/amplitudeLevel i∈Icc (1/2:ℝ) 3∧x∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t}

theorem phaseSupportBand_measurable (i:ℕ)(t:ℝ):MeasurableSet (P.phaseSupportBand i t):=
  (measurableSet_Icc.preimage ((r.smooth k).2.1.continuous.measurable.div_const _)).inter
    (Transport.band_measurable (P.Q i) (r.scale_pos k).le (1/8) 16 t)

/-- Literal amplitude cancellation for every positive density on the
same actual band: M_i² M_i⁻²=1 before the log-time overlap is applied. -/
theorem phase_normalized_density_occupancy (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
    (μ:Measure (Amb (I k).dim))[IsFiniteMeasure μ](hμ:∀ᵐx∂μ,‖x‖=Real.sqrt (I k).dim)
    {D:Amb (I k).dim→ℝ≥0∞}(hD:Measurable D):
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x in P.phaseSupportBand i t,
       ENNReal.ofReal (((amplitudeLevel i)⁻¹)^2)*D x∂μ)≤
      ENNReal.ofReal (3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48))*(∫⁻x,D x∂μ):=by
  have hEq:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x in P.phaseSupportBand i t,
       ENNReal.ofReal (((amplitudeLevel i)⁻¹)^2)*D x∂μ)=
      (∑i∈P.indices,∫⁻t,∫⁻x in P.phaseSupportBand i t,D x∂μ∂logTime T):=by
    unfold recoveryBracket
    apply Finset.sum_congr rfl
    intro i hi
    have hM:0<amplitudeLevel i:=amplitudeLevel_pos i
    let a:=ENNReal.ofReal ((amplitudeLevel i)^2)
    let b:=ENNReal.ofReal (((amplitudeLevel i)⁻¹)^2)
    have hb:b≠⊤:=ENNReal.ofReal_ne_top
    have ha:a≠⊤:=ENNReal.ofReal_ne_top
    have hab:a*b=1:=by
      dsimp [a,b]
      rw [←ENNReal.ofReal_mul (sq_nonneg _),←mul_pow,mul_inv_cancel₀ hM.ne',one_pow,ENNReal.ofReal_one]
    have haWeight:P.list.weight i=a:=by
      change ENNReal.ofReal (amplitudeLevel i)^2=ENNReal.ofReal ((amplitudeLevel i)^2)
      exact (ENNReal.ofReal_pow hM.le 2).symm
    rw [haWeight]
    change a*(∫⁻t,∫⁻x in P.phaseSupportBand i t,b*D x∂μ∂logTime T)=_
    rw [←lintegral_const_mul' _ _ ha]
    apply lintegral_congr
    intro t
    rw [←lintegral_const_mul' _ _ ha]
    apply lintegral_congr
    intro x
    rw [←mul_assoc,hab,one_mul]
  rw [hEq]
  have hOcc:=common_amplitude_density_occupancy P.Q P.indices (r.scale_pos k)
    (by norm_num:(0:ℝ)<1/8) (by norm_num:(1:ℝ)/8≤16) hTU hμ (r.smooth k).2.1.continuous.measurable hD
  change _≤_ at hOcc
  apply hOcc.trans_eq
  have he : (8*Real.log (16/(1/8:ℝ))+Real.log ((2^52:ℝ)*16/(1/8))/48)=8*Real.log 128+Real.log ((2^52:ℝ)*128)/48 := by
    rw [show (16:ℝ)/(1/8)=128 by norm_num,show (2^52:ℝ)*16/(1/8)=(2^52:ℝ)*128 by ring]
  change 3*ENNReal.ofReal (8*Real.log (16/(1/8:ℝ))+Real.log ((2^52:ℝ)*16/(1/8))/48)*_ = _
  rw [he,show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num)]

end RecoveryRetainedSelection
end YauGap.Recovery
