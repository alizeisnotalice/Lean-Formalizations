module
public import Gap.Recovery.Section10.ActualPhasePredecessorOccupancy

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
namespace RecoveryRetainedSelection

/-- The exact P26 corrected tensor, volume gradient and normal charge
budgets after original M_i²-weighted support summation. -/
theorem phase_predecessor_occupied_costs (hTU:∀i∈P.indices,2*T≤(P.Q i).U):
    let n:=(I k).dim
    let W:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    let Z:=roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k)
    (recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x in P.phaseSupportBand i t,
       ENNReal.ofReal (‖Z (P.phasePredecessor i) x‖^2)∂round n))≤
       ENNReal.ofReal W*(∫⁻x,ENNReal.ofReal (hsSq (correctedTensor (I k).ρ (I k).A (r.s k) (r.y k) (r.a k) x))∂round n)∧
    (recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x in P.phaseSupportBand i t,
       ENNReal.ofReal (‖roundH2Gradient (P.phasePredecessor i) x‖^2)∂round n))≤
       ENNReal.ofReal W*(∫⁻x,ENNReal.ofReal (‖gradS (r.y k) x‖^2)∂round n)∧
    (recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x in P.phaseSupportBand i t,
       ENNReal.ofReal (((I k).ρ x*P.list.f i x)^2*(1-hsSq (complement (I k).A x)))∂round n))≤
       ENNReal.ofReal W*(∫⁻x,ENNReal.ofReal (((I k).ρ x*r.a k x)^2*(1-hsSq (complement (I k).A x)))∂round n):=by
  intro n W Z
  have hZ:Continuous (fun x=>hsSq (correctedTensor (I k).ρ (I k).A (r.s k) (r.y k) (r.a k) x)):=
    ((tensorCoordinatesCLM n).continuous.comp
      (((contDiff_roundHess (r.smooth k).1).const_smul (r.s k)).add
        (((I k).pair.1.mul (r.smooth k).2.1).smul (contDiff_proj.sub (I k).pair.2.1))).continuous).norm.pow 2
  have hG:Continuous (fun x=>‖gradS (r.y k) x‖^2):=(contDiff_gradS (r.smooth k).1).continuous.norm.pow 2
  have hD:Continuous (fun x=>(((I k).ρ x*r.a k x)^2*(1-hsSq (complement (I k).A x)))):=
    (((I k).pair.1.continuous.mul (r.smooth k).2.1.continuous).pow 2).mul
      (continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp
        (continuous_proj.sub (I k).pair.2.1.continuous)).norm.pow 2))
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (P.phase_normalized_density_occupancy hTU (round n) (round_support n) hZ.measurable.ennreal_ofReal)
    apply recoveryBracket_mono_ae
    intro i hi;filter_upwards [] with t
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (P.phasePredecessor_corrected i)] with x hx
    change ENNReal.ofReal (‖Z (P.phasePredecessor i) x‖^2)≤_
    rw [hx,ENNReal.ofReal_mul (sq_nonneg _)]
  · apply le_trans _ (P.phase_normalized_density_occupancy hTU (round n) (round_support n) hG.measurable.ennreal_ofReal)
    apply recoveryBracket_mono_ae
    intro i hi;filter_upwards [] with t
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (P.phasePredecessor_gradient i)] with x hx
    rw [hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ENNReal.ofReal_mul (sq_nonneg _)]
  · apply le_trans _ (P.phase_normalized_density_occupancy hTU (round n) (round_support n) hD.measurable.ennreal_ofReal)
    apply recoveryBracket_mono_ae
    intro i hi;filter_upwards [] with t
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (((I k).ρ x*((amplitudeLevel i)⁻¹*r.a k x))^2*(1-hsSq (complement (I k).A x)))≤_
    rw [show ((I k).ρ x*((amplitudeLevel i)⁻¹*r.a k x))^2*(1-hsSq (complement (I k).A x))=
      ((amplitudeLevel i)⁻¹)^2*(( (I k).ρ x*r.a k x)^2*(1-hsSq (complement (I k).A x))) by ring,
      ENNReal.ofReal_mul (sq_nonneg _)]

end RecoveryRetainedSelection
end YauGap.Recovery
