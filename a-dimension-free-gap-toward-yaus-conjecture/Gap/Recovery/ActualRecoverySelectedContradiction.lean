module
public import Gap.Recovery.ActualRecoverySelectedTail
public import Gap.Paper.Selection

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology

set_option maxHeartbeats 4500000 in
/-- Original Proposition 9.1 applied precisely to the retained positive-mass
selection: M28 is the only additional input of this receiver. No new
geometry, cutoff, heat law, sign, or limiting sequence is selected here. -/
theorem recovery_selected_tail_contradiction
    {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
    {p : ∀ k,RoundDensityBounds (I k).ρ} {L : NNReal}
    {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ} {c T α : ℕ→ℝ} {hc : ∀ j,0<c j}
    {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E G : ℝ}
    (Q : RecoverySelectedTail I r p L Nmin j K c T α hc f Pgrad Ptens Pvol V D B₀ E)
    (hD : 0≤D) (hB₀ : 0≤B₀) (hE : 0<E) (hG : 0≤G)
    (hDisplacement : ∀ d>0,∀ h∈Ioc (0:ℝ) (1/2),
      limsup (fun k=>(Q.row k).list.displacement d h) atTop≤ENNReal.ofReal (G*h^(49/200:ℝ))) : False := by
  let J k := E*(Q.row k).correctedCost
  let N k := (Q.row k).errorCost
  let R k := E*((Q.row k).correctedCost+T (k+Q.offset))
  have hJ k : 0≤J k := mul_nonneg hE.le (Q.row k).correctedCost_nonneg
  have hN k : 0≤N k := (Q.row k).errorCost_nonneg
  have hR k : 0≤R k := mul_nonneg hE.le (add_nonneg (Q.row k).correctedCost_nonneg (Q.hT k).1.le)
  have hShift : Tendsto (fun k=>k+Q.offset) atTop atTop := tendsto_add_atTop_nat _
  have hZL : Tendsto (fun k=>(Q.row k).correctedCost) atTop (𝓝 0) :=
    (recovery_selected_corrected_real_zero I r).comp hShift
  have hNL : Tendsto N atTop (𝓝 0) := by
    have h := ((recovery_selected_local_error_real_zero I r).comp hShift).const_mul
      (2*(5*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)))
    simpa only [N,RecoveryRetainedSelection.errorCost,mul_zero,Function.comp_def] using h
  have hJL : Tendsto J atTop (𝓝 0) := by
    simpa only [J,mul_zero] using hZL.const_mul E
  have hRL : Tendsto R atTop (𝓝 0) := by
    simpa only [R,add_zero,mul_zero,Function.comp_def] using (hZL.add (Q.hTL.comp hShift)).const_mul E
  let M := 36*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
  have hLog₁ : 0≤Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
  have hLog₂ : 0≤Real.log ((2^52:ℝ)*8) := Real.log_nonneg (by norm_num)
  have hM : 0≤M := by unfold M; positivity
  have hMass k : (Q.row k).list.mass≤ENNReal.ofReal M := by
    refine (Q.boundedMass k).trans_eq ?_
    unfold M
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤36),← mul_assoc]
    norm_num
  have hZero := recovery_detector_ready_mass_zero
    (fun k=>(I (k+Q.offset)).dim) (fun k=>(I (k+Q.offset)).dim_ge)
    (fun k=>(Q.row k).list) (fun k=>(Q.hT k).2.trans (by norm_num))
    (fun k=>(I (k+Q.offset)).A) (fun k=>(I (k+Q.offset)).pair)
    (fun k=>(Q.row k).g) (fun k=>(Q.row k).V)
    (fun k=>(Q.row k).ψ) (fun k=>(Q.row k).β) (fun k=>(Q.row k).ε)
    hD hB₀ hM hG J N R hJ hN hR hJL hNL hRL Q.ready hMass hDisplacement
  have hL : ENNReal.ofReal (Real.log 2/96)*(1/64:ℝ≥0∞)≤0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hZero Q.positiveMass
  have hp₁ : 0<ENNReal.ofReal (Real.log 2/96) := by
    rw [ENNReal.ofReal_pos]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hp₂ : 0<(1/64:ℝ≥0∞) := by norm_num
  have hPos : 0<ENNReal.ofReal (Real.log 2/96)*(1/64:ℝ≥0∞) :=
    pos_iff_ne_zero.mpr (mul_ne_zero hp₁.ne' hp₂.ne')
  exact (not_lt_of_ge hL) hPos

end YauGap.Recovery
