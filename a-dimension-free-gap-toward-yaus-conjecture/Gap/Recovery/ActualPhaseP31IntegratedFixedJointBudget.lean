module
public import Gap.Recovery.ActualPhaseP31M22BudgetRow
public import Gap.Recovery.ActualPhaseP31WeakRoughM22

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer Comparison Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ G w W q J:Amb n→ℝ}{A U P:Amb n→End n}{dG dw dP:Amb n→Amb n}
  {s:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
set_option maxHeartbeats 3500000 in
theorem P31_integrated_fixed_joint_budget
    {δ M B₀:ℝ}(hs:0<s)(hδ:0<δ)(hB₀:0≤B₀)(hM₀:0≤M)
    (hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
    (hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
    (hSupp:∀ᵐx∂round n,(G x=0∧dG x=0)∨1≤M*W x)
    (hGW:∀ᵐx∂round n,(G x)^2≤M*W x)
    (hw:VolumeHOne w dw)(hwB:∀ᵐx∂round n,|w x|≤M)
    (hWB:∀ᵐx∂round n,W x∈Icc 0 M)(hWm:MemLp W 2 (round n))
    (v:RoundDomain n)(hv:∀ᵐx∂round n,|roundH2Value v x|≤M)
    (hU:MemLp (fun x=>Geometry.tensorCoordinates (U x)) 2 (round n))(hq:MemLp q 2 (round n))
    (hPm:AEStronglyMeasurable (Transfer.projected U q) (round n)) {BP Bθ:ℝ}
    (hPB:∀ᵐx∂round n,‖Transfer.projected U q x‖≤BP)
    (hDP:MemLp dP 2 (round n))
    (hθ:AEStronglyMeasurable (fun x=>ρ x*angle A U q x) (round n))
    (hθB:∀ᵐx∂round n,‖ρ x*angle A U q x‖≤Bθ)
    (hAng:∀ᵐx∂round n,0≤angle A U q x)
    (hFish:ActualWeakFisher (Transfer.projected U q) dP J)(hJi:Integrable J (round n))
    (hGreen:∀(u:RoundDomain n), (∀ᵐx∂round n,|roundH2Value u x|≤M)→
      (∫x,roundH2Value u x*⟪Geometry.tensorCoordinates (Transfer.projected U q x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
        -(∫x,roundH2Value u x*⟪dP x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫x,⟪Transfer.projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n)
    {Zc Dc Vc Fc Ac Nc:ℝ}
    (hZc:(∫x,‖Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*w x) • complement A x-U x)‖^2∂round n)≤Zc)
    (hDc:(∫x,chargeDefectDensity ρ w A x∂round n)≤Dc)
    (hVc:s*‖roundH2Gradient v‖^2≤Vc)
    (hFc:(∫x,weakStressEnergyDensity A dw x∂weighted ρ)≤Fc)
    (hAc:(∫x,W x*ρ x*angle A U q x∂round n)≤Ac)
    (hNc:(∫x,J x∂round n)≤Nc):
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm Wg
    let E:=s*(∫x,‖dG x‖^2∂round n)+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)
    (∫x,⟪Transfer.projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n)+
      δ⁻¹*s⁻¹*(∫x,(roundH2Value u x)^2*ρ x*angle A U q x∂round n)≤
      4*M*s⁻¹*(Zc+Dc)+4*M*Vc+
      (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
      4*M*Fc+M^2*Nc+M*δ⁻¹*s⁻¹*Ac+
      4*δ⁻¹*M^2*(∫x,W x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ∂weighted ρ):=by
  intro u E
  let μ:=round n
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let b x:=δ⁻¹*(G x-roundH2Value u x)
  let db x:=δ⁻¹ • (dG x-roundH2Gradient u x)
  let Z₀:=roundGraphCorrectedTensor A pair.2.1.continuous s u
  let Z₁ x:=Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*w x) • complement A x-U x)
  let Ew (d:Amb n→Amb n):=∫x,weakStressEnergyDensity A d x∂τ
  let eF:=Ew (roundH2Gradient u)
  let eG:=Ew dG
  let eb:=Ew db
  let eW:=Ew dw
  let eL:=∫x,W x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ∂τ
  let defect (g:Amb n→ℝ):=∫x,(ρ x*g x)^2*(1-hsSq (complement A x))∂μ
  let ang:=∫x,W x*ρ x*angle A U q x∂μ
  let N:=∫x,J x∂μ
  obtain ⟨hb,hBound,hCharge,hExt,hEF,hEb⟩:=fixed_resolved_exterior_control hn p pair hs hδ hB₀ Wg hWg hG hGB
  have hu:∀ᵐx∂μ,|roundH2Value u x|≤M:=hBound.mono fun x hx=>hx.1.trans hB₁
  have hbB:∀ᵐx∂μ,|b x|≤M:=hBound.mono fun x hx=>hx.2.trans hB₂
  have heq:∀ᵐx∂μ,δ*b x=G x-roundH2Value u x:=ae_of_all _ fun x=>by unfold b;field_simp
  have hdEq:∀ᵐx∂μ,δ • db x=dG x-roundH2Gradient u x:=ae_of_all _ fun x=>by unfold db;rw [smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
  have hGB':∀ᵐx∂μ,|G x|≤M:=hGB.mono fun x hx=>hx.trans hB₁
  have hMain:=weak_round_M22_rough_at hn pair hs hδ hM₀ u v hu hv hG hb hw hGB' hbB hwB hWB hWm hU hq hPm hPB hDP hθ hθB
      (hGreen u hu) hCharge heq hdEq hSupp hGW hAng hFish hJi
  have hPos:0≤δ⁻¹*s⁻¹*(∫x,(roundH2Value u x)^2*ρ x*angle A U q x∂μ):=by
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    filter_upwards [round_support n,hAng] with x hx hy
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair.2.2.2 x hx).1.le) hy
  have hIntG:Integrable (fun x=>‖dG x‖^2) μ:=hG.2.1.integrable_norm_pow (by norm_num)
  have hEvol:0≤s*(∫x,‖dG x‖^2∂μ):=mul_nonneg hs.le (integral_nonneg fun _=>sq_nonneg _)
  have hEg0:0≤eG:=integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)
  have hEpos:0≤E:=add_nonneg hEvol hEg0
  have hEgle:eG≤E:=le_add_of_nonneg_left hEvol
  have hEx:(∫x,exteriorVolumeDensity pair s u x∂μ)≤(2+2*δ⁻¹)*E:=hExt
  have hV:s*(∫x,‖roundH2Gradient v x‖^2∂μ)≤Vc:=by rw [←hilbert_Lp_normSq];exact hVc
  have hZo:(∫x,‖Z₁ x‖^2∂μ)≤Zc:=hZc
  have heW:eW≤Fc:=hFc
  have hDef' :(∫x,‖roundGraphNormalDefect A pair.2.1.continuous s u x‖^2∂μ)=defect b :=
    by
      rw [P31_normal_defect_readout (pair:=pair) hn u hCharge]
      unfold defect
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by unfold chargeDefectDensity b;dsimp;ring
  have hEx' : (2/s)*((∫x,‖Z₀ x‖^2∂μ)+defect b)+2*s*(∫x,‖roundH2Gradient u x‖^2∂μ)≤(2+2*δ⁻¹)*E:=by
    have hIntZ:Integrable (fun x=>‖Z₀ x‖^2) μ:=(Lp.memLp Z₀).integrable_norm_pow (by norm_num)
    have hIntN:Integrable (fun x=>‖roundGraphNormalDefect A pair.2.1.continuous s u x‖^2) μ:=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    have hIntF:Integrable (fun x=>‖roundH2Gradient u x‖^2) μ:=(Lp.memLp (roundH2Gradient u)).integrable_norm_pow (by norm_num)
    have hIntZN:Integrable (fun x=>(2/s)*(‖Z₀ x‖^2+‖roundGraphNormalDefect A pair.2.1.continuous s u x‖^2)) μ:=(hIntZ.add hIntN).const_mul _
    have hIntFU:Integrable (fun x=>2*s*‖roundH2Gradient u x‖^2) μ:=hIntF.const_mul _
    change (∫x,(2/s)*(‖Z₀ x‖^2+‖roundGraphNormalDefect A pair.2.1.continuous s u x‖^2)+2*s*‖roundH2Gradient u x‖^2∂μ)≤_ at hEx
    rw [integral_add hIntZN hIntFU,
      integral_const_mul,integral_const_mul,integral_add hIntZ hIntN,hDef'] at hEx
    exact hEx
  have hWL : (∫x,W x*(ρ x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ)∂μ)=eL:=by
    unfold eL
    rw [weighted_integral_eq_mul pair]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by ring
  change _≤4*M*s⁻¹*((∫x,‖Z₁ x‖^2∂μ)+(∫x,‖Z₀ x‖^2∂μ)+defect w+defect b)+
    4*M*s*((∫x,‖roundH2Gradient v x‖^2∂μ)+(∫x,‖roundH2Gradient u x‖^2∂μ))+
    M*δ⁻¹*s⁻¹*(∫x,W x*ρ x*angle A U q x∂μ)+
    2*(2*M*((∫x,ρ x*⟪A x (dw x),dw x⟫_ℝ∂μ)+(∫x,ρ x*⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ))+
      (M^2/2)*(∫x,J x∂μ)+
      δ⁻¹*M*((∫x,ρ x*⟪A x (dG x),dG x⟫_ℝ∂μ)+(∫x,ρ x*⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ)+
        2*M*(∫x,W x*(ρ x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ)∂μ))+
        M*((∫x,ρ x*⟪A x (db x),db x⟫_ℝ∂μ)+(∫x,ρ x*⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ))) at hMain
  rw [hWL] at hMain
  rw [P31_stress_integral_round pair (d:=dw),P31_stress_integral_round pair (d:=roundH2Gradient u),
    P31_stress_integral_round pair (d:=dG),P31_stress_integral_round pair (d:=db)] at hMain
  change _≤4*M*s⁻¹*((∫x,‖Z₁ x‖^2∂μ)+(∫x,‖Z₀ x‖^2∂μ)+defect w+defect b)+
    4*M*s*((∫x,‖roundH2Gradient v x‖^2∂μ)+(∫x,‖roundH2Gradient u x‖^2∂μ))+
    M*δ⁻¹*s⁻¹*ang+2*(2*M*(eW+eF)+(M^2/2)*N+δ⁻¹*M*(eG+eF+2*M*eL)+M*(eb+eF)) at hMain
  refine hMain.trans ?_
  have hDefw:(∫x,chargeDefectDensity ρ w A x∂μ)=defect w:=by
    unfold defect
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by unfold chargeDefectDensity;ring
  have hDc':defect w≤Dc:=hDefw ▸ hDc
  have hEF':eF≤E:=hEF.trans hEgle
  have hEB':eb≤4*δ⁻¹^2*E:=hEb.trans (mul_le_mul_of_nonneg_left hEgle (by positivity))
  have hExtMul:=mul_le_mul_of_nonneg_left hEx' (show 0≤2*M by positivity)
  have hZoMul:=mul_le_mul_of_nonneg_left hZo (show 0≤4*M*s⁻¹ by positivity)
  have hDcMul:=mul_le_mul_of_nonneg_left hDc' (show 0≤4*M*s⁻¹ by positivity)
  have hVMul:=mul_le_mul_of_nonneg_left hV (show 0≤4*M by positivity)
  have hWMul:=mul_le_mul_of_nonneg_left heW (show 0≤4*M by positivity)
  have hNMul:=mul_le_mul_of_nonneg_left hNc (sq_nonneg M)
  have hAMul:=mul_le_mul_of_nonneg_left hAc (show 0≤M*δ⁻¹*s⁻¹ by positivity)
  have hFMul:=mul_le_mul_of_nonneg_left hEF' (show 0≤6*M+2*δ⁻¹*M by positivity)
  have hGMul:=mul_le_mul_of_nonneg_left hEgle (show 0≤2*δ⁻¹*M by positivity)
  have hbMul:=mul_le_mul_of_nonneg_left hEB' (show 0≤2*M by positivity)
  rw [div_eq_mul_inv] at hExtMul
  nlinarith only [hExtMul,hZoMul,hDcMul,hVMul,hWMul,hNMul,hAMul,hFMul,hGMul,hbMul]
end YauGap.Recovery
