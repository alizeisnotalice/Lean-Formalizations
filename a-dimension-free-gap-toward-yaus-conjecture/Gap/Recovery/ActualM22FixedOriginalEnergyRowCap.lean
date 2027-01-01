module
public import Gap.Recovery.ActualPhaseP31IntegratedFixedOriginalEnergy
public import Gap.Recovery.ActualPhaseP31AccumulatedCosts
public import Gap.Recovery.ActualPhaseP31AccumulatedRemainder
public import Gap.Recovery.ActualPhaseP31AccumulatedRotation
public import Gap.Recovery.ActualPhaseP31AccumulatedAngleReadout
public import Gap.Recovery.ActualPhaseP31AccumulatedAngleTargetReadout
public import Gap.Recovery.ActualPhaseP31AccumulatedScalarBudget
public import Gap.Recovery.ActualPhaseP31FixedOriginalEnergyRow
public import Gap.Recovery.ActualM22AccumulatedCostsCap

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 4300000 in
theorem actual_M22_fixed_original_energy_row_cap
    (W:ActualP31CommonJet B f)(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hLaw:raw (ρ*W₀)=X.law)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv f x|≤D)
    {WC:ℝ}(hWC:0≤WC)(hUpper:∀ᵐx∂round n,X.weight x≤WC)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)
    {δ M B₀:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)
    (hWM:WC≤M)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMW:2*commonBandLength c C≤M)(hMC:massConstant C*residence c C≤M)
    (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
    (hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
    (hGS:∀ᵐx∂round n,(G x=0∧dG x=0)∨1≤M*X.weight x)
    (hGW:∀ᵐx∂round n,(G x)^2≤M*X.weight x):
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
    let F₀:=fun x=>min (M^2) ((roundH2Value u x)^2)
    let L:=∫t,actualP31CommonGraph W h t∂logTime T
    let H:=commonBandLength c C
    let Db:=∫⁻t,∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x)∂round n∂logTime T
    let Nb:=actualP31CommonFisher (fun _ : ℕ=>X) (i:=0) W
    let Ab:=mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X (f^2))
    let Vb:=(X.law univ).toReal
    let E:=‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)
    let Tb:=∫x,X.weight x*⟪A x (roundH2Gradient L x),roundH2Gradient L x⟫_ℝ∂weighted ρ
    (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n∂logTime T)+
      ENNReal.ofReal (δ⁻¹*s⁻¹)*mixedTime T h (RoundNormal.angularI n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))≤
      ENNReal.ofReal (4*M*s⁻¹*‖Z.total‖^2+4*M*s⁻¹*H*Db.toReal+4*M*massConstant C*residence c C*H*Vb+
        (2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
        (8*M*H+M^2)*Nb.toReal+M*δ⁻¹*s⁻¹*Ab.toReal+4*δ⁻¹*M^2*Tb):=by
  intro u F₀ L H Db Nb Ab Vb E Tb
  let μ:=round n
  let τ:=weighted ρ
  have hAC:μ≪τ:=Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hM₀:0≤M:=by linarith
  have hs:=B.hs
  have hH:0≤H:=commonBandLength_nonneg B.hc B.hcc
  have hMassC:0≤massConstant C*residence c C:=mul_nonneg
    (by unfold massConstant;have hC:=B.hc.trans_le B.hcc;positivity) (residence_nonneg B.hc B.hcc)
  obtain ⟨a,ha,hCut⟩:=actual_P31_common_late_cutoff B
  let ν:=(logTime T).restrict (Ioi a)
  let w x:=∫t,W.val t x∂ν
  let dw x:=∫t,W.grad t x∂ν
  let U x:=∫t,P31rotatedNormal W h t x∂ν
  let q x:=∫t,P31rotatedScalar W h t x∂ν
  let P x:=∫t,P31rotatedStress W h t x∂ν
  let dP x:=∫t,P31rotatedCurrent W h t x∂ν
  let FJ x:=∫t,P31rotatedFisher W h t x∂ν
  have hwEq:actualP31IntegratedWeight W=ᵐ[μ]w:=P31_late_integral_ae (T:=T) (a:=a) W.measurable_val (by
    filter_upwards [ae_time T] with t ht hta
    exact (round_support n).mono fun x hx=>(W.support t ht x (hCut t ht hta x hx)).1)
  have hdwEq:actualP31IntegratedDerivative W=ᵐ[μ]dw:=P31_late_integral_ae (T:=T) (a:=a) W.measurable_grad (by
    filter_upwards [ae_time T] with t ht hta
    exact (round_support n).mono fun x hx=>(W.support t ht x (hCut t ht hta x hx)).2)
  have hwFull:=actual_M22_integrated_weak_source_cap W hF hD hDeriv hWC hUpper
  have hw:VolumeHOne w dw:=volumeHOne_congr_ae hwFull.1 hwEq hdwEq
  have hwB:∀ᵐx∂μ,|w x|≤M:=by
    filter_upwards [hwEq,hwFull.2.1] with x hx hy
    rw [←hx,abs_of_nonneg hy.1]
    exact hy.2.trans hMW
  have hWB:∀ᵐx∂μ,X.weight x∈Icc 0 M:=hUpper.mono fun x hx=>⟨(X.weight_bounded hs.le).1 x,hx.trans hWM⟩
  have hWm:MemLp X.weight 2 μ:=(actual_common_weight_HOne X hs.le).1
  have hGprod:=(actual_M22_common_jet_prod_memLp_cap W hF hD hDeriv hWC hUpper).2
  have hRot:=actual_P31_accumulated_rotation W hh.1 ha hGprod
  obtain ⟨hUm,hqm,hPm,hDm,hUL,hqL,hDL,⟨R,hR,hRB⟩,hPE,hAng,hGreen⟩:=hRot
  have hCosts:=actual_M22_accumulated_costs_cap W hf hfC hF hSupp hD hDeriv hWC hUpper
  have hFi:=actual_P31_integrated_fisher W hf hfC hF hSupp hh.1 ha hGprod hCosts.1
  have hFish:ActualWeakFisher (Transfer.projected U q) dP FJ:=by
    refine ⟨?_,hFi.1.nonneg,?_⟩
    · filter_upwards [hFi.1.positive,hPE] with x hx he
      rwa [he]
    · filter_upwards [hFi.1.bound,hPE] with x hx he
      rwa [he]
  have hPMe:AEStronglyMeasurable (Transfer.projected U q) μ:=hPm.aestronglyMeasurable.congr hPE.symm
  have hPB:∀ᵐx∂μ,‖Transfer.projected U q x‖≤R:=by
    filter_upwards [hRB,hPE] with x hx he
    rw [he]
    exact hx.2.2
  obtain ⟨Rρ,hRρ⟩:=norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
  let J:=tensorCoordinatesCLM n
  have hθ:AEStronglyMeasurable (fun x=>ρ x*angle A U q x) μ:=
    (pair.1.continuous.measurable.mul (hqm.sub (((J.continuous.comp (continuous_complement pair.2.1.continuous)).measurable).inner
      (J.continuous.measurable.comp hUm)))).aestronglyMeasurable
  have hθB:∀ᵐx∂μ,‖ρ x*angle A U q x‖≤max Rρ 0*(2*R):=by
    filter_upwards [hRρ,hRB,round_support n] with x hx hy hr
    rw [norm_mul]
    apply mul_le_mul (hx.trans (le_max_left _ _)) _ (norm_nonneg _) (le_max_right _ _)
    unfold angle
    have hComp:‖J (complement A x)‖≤1:=by
      apply le_of_sq_le_sq _ (by norm_num)
      exact (complement_hsSq_le_one hn hr (pair.2.2.2 x hr).2.1).trans_eq (by norm_num)
    have hN:‖⟪J (complement A x),J (U x)⟫_ℝ‖≤R:=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hComp).trans hy.1)
    exact (norm_sub_le _ _).trans ((add_le_add hy.2.1 hN).trans_eq (by ring))
  have hGr:∀(u:RoundDomain n),(∀ᵐx∂μ,|roundH2Value u x|≤M)→
    (∫x,roundH2Value u x*⟪Geometry.tensorCoordinates (Transfer.projected U q x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂μ)=
      -(∫x,roundH2Value u x*⟪dP x,roundH2Gradient u x⟫_ℝ∂μ)-
      ∫x,⟪Transfer.projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ:=by
    intro z hz
    have h1:(∫x,roundH2Value z x*⟪Geometry.tensorCoordinates (Transfer.projected U q x),Geometry.tensorCoordinates (roundH2Hess z x)⟫_ℝ∂μ)=
        ∫x,roundH2Value z x*⟪Geometry.tensorCoordinates (P x),Geometry.tensorCoordinates (roundH2Hess z x)⟫_ℝ∂μ:=by
      apply integral_congr_ae;filter_upwards [hPE] with x hx;rw [hx]
    have h2:(∫x,⟪Transfer.projected U q x (roundH2Gradient z x),roundH2Gradient z x⟫_ℝ∂μ)=
      ∫x,⟪P x (roundH2Gradient z x),roundH2Gradient z x⟫_ℝ∂μ:=by
      apply integral_congr_ae;filter_upwards [hPE] with x hx;rw [hx]
    rw [h1,h2]
    exact hGreen z M hM₀ hz
  have hV:=actual_P31_common_integrated_scalar_budget W W₀ hW₀ hW hLaw hf.continuous.measurable hF hSupp hh hT
  have hPow:h^gainExponent≤1:=Real.rpow_le_one hh.1.le hh.2 (by unfold gainExponent;norm_num)
  have hL:∀ᵐx∂μ,|roundH2Value L x|≤M:=hV.1.mono fun x hx=>by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans ((mul_le_of_le_one_right hMassC hPow).trans hMC)
  have hVc:s*‖roundH2Gradient L‖^2≤massConstant C*residence c C*H*Vb:=hV.2.trans
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg hMassC hH) hPow) ENNReal.toReal_nonneg))
  have hZo:=actual_P31_accumulated_remainder W hh hT Z ha hCut
  have hDc:(∫x,chargeDefectDensity ρ w A x∂μ)≤H*Db.toReal:=by
    have he:(∫x,chargeDefectDensity ρ w A x∂μ)=∫x,chargeDefectDensity ρ (actualP31IntegratedWeight W) A x∂μ:=by
      apply integral_congr_ae;filter_upwards [hwEq] with x hx;unfold chargeDefectDensity;rw [hx]
    rw [he];exact hCosts.2.2.2.2
  have hFc:(∫x,weakStressEnergyDensity A dw x∂τ)≤2*H*Nb.toReal:=by
    have he:(∫x,weakStressEnergyDensity A dw x∂τ)=∫x,weakStressEnergyDensity A (actualP31IntegratedDerivative W) x∂τ:=by
      apply integral_congr_ae
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le hdwEq] with x hx
      unfold weakStressEnergyDensity;rw [hx]
    rw [he];exact hCosts.2.2.2.1
  have hNc:(∫x,FJ x∂μ)≤Nb.toReal:=hFi.2.2.trans_eq hCosts.2.2.1
  have hAc:(∫x,X.weight x*ρ x*angle A U q x∂μ)=Ab.toReal:=by
    unfold Ab
    rw [actual_P31_accumulated_angle_readout W W₀ hW₀ hW hf.continuous.measurable hF hh.1 ha hCut,ENNReal.toReal_ofReal]
    apply integral_nonneg_of_ae
    filter_upwards [round_support n,hAng] with x hx hy
    exact mul_nonneg (mul_nonneg ((X.weight_bounded hs.le).1 x) (pair.2.2.2 x hx).1.le) hy
  have hBudget:=P31_integrated_fixed_original_energy_budget (hn:=hn) (p:=p) (pair:=pair) hs hδ hB₀ hM₀ hB₁ hB₂ Wg hWg hG hGB hGS hGW hw hwB hWB hWm L hL
    hUL hqL hPMe hPB hDL hθ hθB hAng hFish hFi.2.1 hGr hZo hDc hVc hFc hAc.le hNc
  have hRead:=actual_P31_accumulated_projected_readout W W₀ hW₀ hW hh.1 ha hCut (Lp.memLp (roundH2Gradient u))
  have he:(∫x,⟪P x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ)=∫x,⟪Transfer.projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ:=by
    apply integral_congr_ae;filter_upwards [hPE] with x hx;rw [hx]
  have hF₀:Charge F₀:=by
    refine ⟨measurable_const.min ((Lp.stronglyMeasurable (roundH2Value u)).measurable.pow_const 2),⟨M^2,?_⟩,?_⟩
    · intro x hx
      rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_left _ _
    · intro x hx
      exact le_min (sq_nonneg _) (sq_nonneg _)
  have hF₀Eq:∀ᵐx∂μ,F₀ x=(roundH2Value u x)^2:=by
    obtain ⟨_,hBound,_,_,_,_⟩:=fixed_resolved_exterior_control hn p pair hs hδ hB₀ Wg hWg hG hGB
    filter_upwards [hBound] with x hx
    have h:=pow_le_pow_left₀ (abs_nonneg _) (hx.1.trans hB₁) 2
    change min (M^2) ((roundH2Value u x)^2)=(roundH2Value u x)^2
    exact min_eq_right (by simpa only [sq_abs] using h)
  have hAngleRead:=actual_P31_accumulated_angle_target_readout W W₀ hW₀ hW F₀ hF₀ hf.continuous.measurable hF hh.1 ha hCut
  have hAngleEq:(∫x,F₀ x*ρ x*angle A U q x∂μ)=∫x,(roundH2Value u x)^2*ρ x*angle A U q x∂μ:=by
    apply integral_congr_ae
    filter_upwards [hF₀Eq] with x hx
    rw [hx]
  have hθPos:0≤∫x,(roundH2Value u x)^2*ρ x*angle A U q x∂μ:=by
    apply integral_nonneg_of_ae
    filter_upwards [round_support n,hAng] with x hx hy
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair.2.2.2 x hx).1.le) hy
  have hProjPos:0≤∫x,⟪Transfer.projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ:=
    integral_nonneg_of_ae (hFish.positive.mono fun x hx=>hx _)
  rw [hRead,he,hAngleRead,hAngleEq,←ENNReal.ofReal_mul (by positivity:0≤δ⁻¹*s⁻¹),
    ←ENNReal.ofReal_add hProjPos (mul_nonneg (by positivity) hθPos)]
  apply ENNReal.ofReal_le_ofReal
  refine hBudget.trans_eq ?_
  change 4*M*s⁻¹*(‖Z.total‖^2+H*Db.toReal)+4*M*(massConstant C*residence c C*H*Vb)+
     _+4*M*(2*H*Nb.toReal)+M^2*Nb.toReal+M*δ⁻¹*s⁻¹*Ab.toReal+4*δ⁻¹*M^2*Tb=_
  ring

end YauGap.Recovery
