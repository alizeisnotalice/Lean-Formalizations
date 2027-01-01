module
public import Gap.Recovery.ActualPhaseP31BorelM22At
public import Gap.Endpoint.FixedResolvedExteriorControl
public import Gap.Recovery.ActualPhaseP31ScalarBefore
public import Gap.Recovery.ActualPhaseP31CommonAngleBudget
public import Gap.Core.Transfer.Mixing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer Comparison Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

theorem P31_normal_defect_readout (hn:0<n) {s:ℝ}(u:RoundDomain n){b:Amb n→ℝ}
    (hCharge:∀ᵐx∂round n,s*roundH2D n u x=ρ x*b x) :
    (∫x,‖roundGraphNormalDefect A pair.2.1.continuous s u x‖^2∂round n)=
      ∫x,chargeDefectDensity ρ b A x∂round n :=by
  apply integral_congr_ae
  filter_upwards [round_support n,roundGraphNormalDefect_ae pair.2.1.continuous s u,hCharge] with x hx he hb
  rw [he,hb,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1))]
  unfold chargeDefectDensity
  ring

theorem P31_stress_integral_round (pair:SmoothPair ρ A) {d:Amb n→Amb n} :
    (∫x,ρ x*⟪A x (d x),d x⟫_ℝ∂round n)=
      ∫x,weakStressEnergyDensity A d x∂weighted ρ :=by
  rw [weighted_integral_eq_mul pair]
  rfl

theorem P31_scalar_rotation_integral {N:Amb n→ℝ}(t:NNReal)(hN:Integrable N (round n)) :
    (∫x,scalarRotationHeat hn t N x∂round n)=∫x,N x∂round n :=by
  let h:=rotation_marginal hn t
  have hi:=h.integrable_comp_of_integrable hN
  exact (integral_prod _ hi).symm.trans
    ((integral_map h.measurable.aemeasurable (hN.aestronglyMeasurable.mono_measure h.map_eq.le)).symm.trans (by rw [h.map_eq]))

set_option maxHeartbeats 3500000 in
theorem actual_P31_M22_budget_row (B:Transport.Range X c C T)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hsupp:∀x∉Icc c C,f x=0)
    (W:ActualP31CommonJet B f){t h:ℝ}(ht:t∈Ioc 0 T)(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)
    (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    {δ M B₀:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)
    (hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)(hC:M≥massConstant C)
    (hUpper:∀ᵐx∂round n,X.weight x≤2)
    (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
    (hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
    (hSupp:∀ᵐx∂round n,(G x=0∧dG x=0)∨1≤M*X.weight x)
    (hGW:∀ᵐx∂round n,(G x)^2≤M*X.weight x) :
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
    let v:=actualP31CommonPrimitive W h t hh.1 ht
    let U:=tensorRotationHeat hn (h*t).toNNReal (normalChargeTensor ρ A (W.val t))
    let q:=scalarRotationHeat hn (h*t).toNNReal (ρ*(W.val t))
    let E:=(∫x,s*‖dG x‖^2∂round n)+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)
    let N:=∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ
    let m:=∫x,W.val t x∂weighted ρ
    (∫x,⟪projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n)+
      δ⁻¹*s⁻¹*(∫x,(roundH2Value u x)^2*ρ x*angle A U q x∂round n)≤
      4*M*s⁻¹*‖Z.tensor t‖^2+
      4*M*s⁻¹*(∫x,chargeDefectDensity ρ (W.val t) A x∂round n)+
      4*M*massConstant C*m+
      (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
      (8*M+M^2)*N+
      M*δ⁻¹*s⁻¹*RoundNormal.angularI n hn ρ A (h*t) (W₀∘radial n)
        ((W₀*commonScaleFactor X (f^2) t)∘radial n)+
      4*δ⁻¹*M^2*(∫x,X.weight x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ∂weighted ρ)
    :=by
  intro u v U q E N m
  let μ:=round n
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let b x:=δ⁻¹*(G x-roundH2Value u x)
  let db x:=δ⁻¹ • (dG x-roundH2Gradient u x)
  let w:=W.val t
  let dw:=W.grad t
  let Z₀:=roundGraphCorrectedTensor A pair.2.1.continuous s u
  let Z₁ x:=Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*w x) • complement A x-U x)
  let Ew (d : Amb n→Amb n):=∫x,weakStressEnergyDensity A d x∂τ
  let eF:=Ew (roundH2Gradient u)
  let eG:=Ew dG
  let eb:=Ew db
  let eW:=Ew dw
  let eL:=∫x,X.weight x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ∂τ
  let defect (g : Amb n→ℝ):=∫x,(ρ x*g x)^2*(1-hsSq (complement A x))∂μ
  let ang:=RoundNormal.angularI n hn ρ A (h*t) (W₀∘radial n)
        ((W₀*commonScaleFactor X (f^2) t)∘radial n)
  have hs:=B.hs
  have hM₀:0≤M:=by linarith
  have hWB:∀ᵐx∂μ,X.weight x∈Icc 0 M:=hUpper.mono fun x hx=>⟨(X.weight_bounded hs.le).1 x,hx.trans hM⟩
  have hWm:MemLp X.weight 2 μ:=(actual_common_weight_HOne X hs.le).1
  obtain ⟨hb,hBound,hCharge,hExt,hEF,hEb⟩:=fixed_resolved_exterior_control hn p pair hs hδ hB₀ Wg hWg hG hGB
  have hu:∀ᵐx∂μ,|roundH2Value u x|≤M:=hBound.mono fun x hx=>hx.1.trans hB₁
  have hbB:∀ᵐx∂μ,|b x|≤M:=hBound.mono fun x hx=>hx.2.trans hB₂
  have heq:∀ᵐx∂μ,δ*b x=G x-roundH2Value u x:=ae_of_all _ fun x=>by unfold b;field_simp
  have hdEq:∀ᵐx∂μ,δ • db x=dG x-roundH2Gradient u x:=ae_of_all _ fun x=>by unfold db;rw [smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
  have hGB':∀ᵐx∂μ,|G x|≤M:=hGB.mono fun x hx=>hx.trans hB₁
  have hwB:∀ᵐx∂μ,|w x|≤M:=ae_of_all _ fun x=>by rw [abs_of_nonneg (W.bounded t x).1];exact (W.bounded t x).2.trans hM
  have hPrim:=actual_P31_common_primitive_before B hF W ht hh
  have hPow:h^gainExponent≤1:=Real.rpow_le_one hh.1.le hh.2 (by unfold gainExponent;norm_num)
  have hMass:0≤m:=integral_nonneg fun x=>(W.bounded t x).1
  have hC0:0≤massConstant C:=by unfold massConstant;have hC:=B.hc.trans_le B.hcc;positivity
  have hL':∀ᵐx∂μ,|roundH2Value v x|≤M:=hPrim.1.mono fun x hx=>by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans ((mul_le_of_le_one_right hC0 hPow).trans hC)
  have hJ0:Integrable (fun x=>ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x)) μ:=
    (actual_P31_common_jet_fisher B hf hfC hF hsupp W ht).2.1
  have hMain:=actual_borel_round_M22_at hn pair hs (mul_pos hh.1 ht.1) hδ hM₀ u v
    hu hL' hG hb (W.weak t ht) hGB' hbB hwB hWB hWm
    (Measurable.of_uncurry_left W.measurable_val) (Measurable.of_uncurry_left W.measurable_grad)
    (ae_of_all _ fun x=>(W.bounded t x).1) (W.zero t ht) hJ0 hCharge heq hdEq hSupp hGW
  have hNrot':(∫x,scalarRotationHeat hn (h*t).toNNReal
      (fun x=>ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x)) x∂μ)=N:=by
    rw [P31_scalar_rotation_integral (hn:=hn) _ hJ0]
    unfold N
    rw [weighted_integral_eq_mul pair]
  have hIntG:Integrable (fun x=>‖dG x‖^2) μ:=hG.2.1.integrable_norm_pow (by norm_num)
  have hEvol:0≤∫x,s*‖dG x‖^2∂μ:=integral_nonneg fun _=>mul_nonneg hs.le (sq_nonneg _)
  have hEg0:0≤eG:=integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)
  have hEpos:0≤E:=add_nonneg hEvol hEg0
  have hEgle:eG≤E:=le_add_of_nonneg_left hEvol
  have hEx:(∫x,exteriorVolumeDensity pair s u x∂μ)≤(2+2*δ⁻¹)*E:=by
    unfold E
    rw [integral_const_mul]
    exact hExt
  have hV : s*(∫x,‖roundH2Gradient v x‖^2∂μ)≤massConstant C*m:=by
    rw [←hilbert_Lp_normSq]
    exact hPrim.2.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0 hPow) hMass)
  have hZo: (∫x,‖Z₁ x‖^2∂μ)≤‖Z.tensor t‖^2:=actual_P31_common_tensor_at B W hh hT Z ht
  have hDw:Integrable (weakStressEnergyDensity A dw) τ:=weak_stress_energy_integrable pair
    ((W.weak t ht).2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le)
  have hNI:Integrable (fun x=>⟪A x (dw x),dw x⟫_ℝ/w x) τ:=
    (actual_P31_common_jet_fisher B hf hfC hF hsupp W ht).1
  have heW:eW≤2*N:=by
    rw [←integral_const_mul]
    apply integral_mono_ae hDw (hNI.const_mul 2)
    filter_upwards [pair.2.2.1.2.2.2.1,(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (W.zero t ht)] with x hx hz
    have hB:=W.bounded t x
    change ⟪A x (dw x),dw x⟫_ℝ≤2*(⟪A x (dw x),dw x⟫_ℝ/w x)
    rcases hB.1.eq_or_lt with h0|hp
    · have hdz:dw x=0:=hz h0.symm
      rw [hdz,map_zero,inner_zero_right,zero_div,mul_zero]
    · rw [←mul_div_assoc,le_div_iff₀ hp,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hB.2 (hx.2.2.1 _)
  have hAng:(∫x,X.weight x*ρ x*angle A U q x∂μ)=ang:=
    actual_common_P31_angle_cost_at B hf.continuous.measurable hF W W₀ hW₀ hW ht hh.1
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
  have hWL : (∫x,X.weight x*(ρ x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ)∂μ)=eL:=by
    unfold eL
    rw [weighted_integral_eq_mul pair]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by ring
  change _≤4*M*s⁻¹*((∫x,‖Z₁ x‖^2∂μ)+(∫x,‖Z₀ x‖^2∂μ)+defect w+defect b)+
    4*M*s*((∫x,‖roundH2Gradient v x‖^2∂μ)+(∫x,‖roundH2Gradient u x‖^2∂μ))+
    M*δ⁻¹*s⁻¹*(∫x,X.weight x*ρ x*angle A U q x∂μ)+
    2*(2*M*((∫x,ρ x*⟪A x (dw x),dw x⟫_ℝ∂μ)+(∫x,ρ x*⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ))+
      (M^2/2)*(∫x,scalarRotationHeat hn (h*t).toNNReal (fun x=>ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x)) x∂μ)+
      δ⁻¹*M*((∫x,ρ x*⟪A x (dG x),dG x⟫_ℝ∂μ)+(∫x,ρ x*⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ)+
        2*M*(∫x,X.weight x*(ρ x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ)∂μ))+
        M*((∫x,ρ x*⟪A x (db x),db x⟫_ℝ∂μ)+(∫x,ρ x*⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ))) at hMain
  rw [hAng,hNrot',hWL] at hMain
  rw [P31_stress_integral_round pair (d:=dw),P31_stress_integral_round pair (d:=roundH2Gradient u),
    P31_stress_integral_round pair (d:=dG),P31_stress_integral_round pair (d:=db)] at hMain
  change _≤4*M*s⁻¹*((∫x,‖Z₁ x‖^2∂μ)+(∫x,‖Z₀ x‖^2∂μ)+defect w+defect b)+
    4*M*s*((∫x,‖roundH2Gradient v x‖^2∂μ)+(∫x,‖roundH2Gradient u x‖^2∂μ))+
    M*δ⁻¹*s⁻¹*ang+2*(2*M*(eW+eF)+(M^2/2)*N+δ⁻¹*M*(eG+eF+2*M*eL)+M*(eb+eF)) at hMain
  refine hMain.trans ?_
  have hDefw : (∫x,chargeDefectDensity ρ (W.val t) A x∂round n)=defect w:=by
    unfold defect w
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by unfold chargeDefectDensity;dsimp;ring
  rw [hDefw]
  change _ ≤ 4*M*s⁻¹*‖Z.tensor t‖^2+4*M*s⁻¹*defect w+4*M*massConstant C*m+
    (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
    (8*M+M^2)*N+M*δ⁻¹*s⁻¹*ang+4*δ⁻¹*M^2*eL
  have hEF':eF≤E:=hEF.trans hEgle
  have hEB':eb≤4*δ⁻¹^2*E:=hEb.trans (mul_le_mul_of_nonneg_left hEgle (by positivity))
  have hExtMul:=mul_le_mul_of_nonneg_left hEx' (show 0≤2*M by positivity)
  have hZoMul:=mul_le_mul_of_nonneg_left hZo (show 0≤4*M*s⁻¹ by positivity)
  have hVMul:=mul_le_mul_of_nonneg_left hV (show 0≤4*M by positivity)
  have hWMul:=mul_le_mul_of_nonneg_left heW (show 0≤4*M by positivity)
  have hFMul:=mul_le_mul_of_nonneg_left hEF' (show 0≤6*M+2*δ⁻¹*M by positivity)
  have hGMul:=mul_le_mul_of_nonneg_left hEgle (show 0≤2*δ⁻¹*M by positivity)
  have hbMul:=mul_le_mul_of_nonneg_left hEB' (show 0≤2*M by positivity)
  rw [div_eq_mul_inv] at hExtMul
  nlinarith only [hExtMul,hZoMul,hVMul,hWMul,hFMul,hGMul,hbMul]
end YauGap.Recovery
