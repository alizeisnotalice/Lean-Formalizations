module
public import Gap.Recovery.ActualPhaseP31FixedProjection
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}

set_option maxHeartbeats 2600000 in
theorem actual_P31_selected_trace_uniform:
    ∃ D₀≥0,∀ {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
    {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
    {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
    {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    {Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256:ℝ) 64 T}
    {Pgrad Pang:ℝ}(Y:P31SelectedCosts P Bwide Pgrad Pang)(hPg:0≤Pgrad)(hPa:0≤Pang)
    {D:ℝ}(hDeriv:∀x,|deriv phaseP31CommonProfile x|≤D)
    (hT:T≤1)(hSmall:((64:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*T^48≤1)
    {h:ℝ}(hh:h∈Ioc 0 1),
    let U:=P31FisherBudget D Pgrad
    let Ctrace:=2*(transportConstant 64*(1+residence (1/256) 64)*U+D₀*Pang)
    0≤Ctrace ∧
    recoveryBracket P.indices P.list.weight T (fun i t=>if hi:i∈P.indices then
      ∫⁻x,ENNReal.ofReal (Y.W₀ i x*⟪(I k).A x (roundH2Gradient (actualP31CommonGraph (Y.J₀ i hi) h t) x),
        roundH2Gradient (actualP31CommonGraph (Y.J₀ i hi) h t) x⟫_ℝ)∂weighted (I k).ρ else 0)≤ENNReal.ofReal Ctrace ∧
    (∑i∈P.indices.attach,P.list.weight i.val*(∫⁻x,ENNReal.ofReal (Y.W₀ i.val x*⟪(I k).A x
       (roundH2Gradient (∫t,actualP31CommonGraph (Y.J₀ i.val i.property) h t∂logTime T) x),
        roundH2Gradient (∫t,actualP31CommonGraph (Y.J₀ i.val i.property) h t∂logTime T) x⟫_ℝ)∂weighted (I k).ρ))≤ENNReal.ofReal Ctrace:=by
  obtain ⟨D₁,hD₁,hBefore⟩:=actual_common_M21_before_retained (c:=1/256) (C:=64) (by norm_num) (by norm_num)
  obtain ⟨D₂,hD₂,hAcc⟩:=actual_common_M21_accumulated_retained (c:=1/256) (C:=64) (by norm_num) (by norm_num)
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  intro I B r p L Nmin j J k K T α c hc P Bwide Pgrad Pang Y hPg hPa D hDeriv hT hSmall h hh U Ctrace
  have hn:0<(I k).dim:=zero_lt_two.trans_le (I k).dim_ge
  have hs:=r.scale_pos k
  have hP:=phaseP31CommonProfile_requirements
  have hSupp(v:ℝ)(hv:phaseP31CommonProfile v≠0):1/256≤v∧v≤64:=by
    exact not_not.mp (fun h=>hv (hP.2.2.2.1 v h))
  have hH:=commonBandLength_nonneg (by norm_num:(0:ℝ)<1/256) (by norm_num:(1/256:ℝ)≤64)
  have hU:0≤U:=by unfold U P31FisherBudget;positivity
  have hRes:=residence_nonneg (by norm_num:(0:ℝ)<1/256) (by norm_num:(1/256:ℝ)≤64)
  have hTr:0≤transportConstant 64:=by unfold transportConstant massConstant;positivity
  have hC:0≤Ctrace:=by unfold Ctrace;have hM:0≤max D₁ D₂:=hD₁.trans (le_max_left _ _);positivity
  have hF:=Y.fisher_bound hPg hDeriv
  let s:=r.s k
  have hAngle:∀β∈Ioc (0:ℝ) 1,
      (∑i∈P.indices,P.list.weight i*mixedTime T β (RoundNormal.angularIHat (I k).dim hn (I k).ρ (I k).A)
         (Y.W₀ i) (Y.W₀ i) (commonScaleFactor (P.Q i) (fun v=>phaseP31CommonProfile v^2)))≤ENNReal.ofReal (s*Pang):=by
    intro β hb
    rw [mul_comm]
    exact (Y.angle β hb).2
  have hBeforeRow:=hBefore hn P.indices P.list.weight P.Q hs (fun i hi=>(Bwide i hi).hU) hSmall
    Y.W₀ (fun i _=>Y.hW₀ i) (fun i _=>Y.hW i) hP.1 hP.2.2.1 hSupp Bwide Y.J₀ hh (mul_nonneg hs.le hPa) hU hAngle hF.2.2 hF.2.1
  have hAccRow:=hAcc hn P.indices P.list.weight (fun i _=>ENNReal.pow_ne_top ENNReal.ofReal_ne_top) P.Q hs hSmall hT
    Y.W₀ (fun i _=>Y.hW₀ i) (fun i _=>Y.hW i) hP.1.continuous hP.2.2.1 hSupp Bwide Y.J₀ hh (mul_nonneg hs.le hPa) hU hAngle hF.2.2 hF.2.1
  have hPow:h^gainExponent≤1:=Real.rpow_le_one hh.1.le hh.2 (by unfold gainExponent;norm_num)
  have hPow':h^(49/100:ℝ)≤1:=Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  refine ⟨hC,?_,?_⟩
  · refine hBeforeRow.trans ((actual_P31_M21_normalized_bound hs (by norm_num) hh hD₁ hU hPa).trans (ENNReal.ofReal_le_ofReal ?_))
    refine (mul_le_of_le_one_right (by positivity) hPow).trans ?_
    unfold Ctrace
    have hA:=mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) hPa
    have hB:transportConstant 64*U≤transportConstant 64*(1+residence (1/256) 64)*U:=by nlinarith [mul_nonneg (mul_nonneg hTr hRes) hU]
    linarith
  · refine hAccRow.trans ((commonM21_accumulated_scale_algebra (by norm_num) (by norm_num) hD₂ hs hh hPa hU).trans (ENNReal.ofReal_le_ofReal ?_))
    refine (mul_le_of_le_one_right (by positivity) hPow').trans ?_
    unfold Ctrace
    have hA:=mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) hPa
    have hB:transportConstant 64*residence (1/256) 64*U≤transportConstant 64*(1+residence (1/256) 64)*U:=by nlinarith [mul_nonneg hTr hU]
    linarith
end YauGap.Recovery
