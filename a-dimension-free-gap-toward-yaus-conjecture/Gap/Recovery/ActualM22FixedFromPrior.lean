module
public import Gap.Recovery.ActualM22SingleTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

set_option maxHeartbeats 4000000 in
/-- Original M22, receiving the actual preceding M6/M13/M18 component
budgets on the very same common physical source. The output is a true
supremum over every heat fraction, with only the original input mass +
intrinsic energy. The central cutoff is the original unscaled one. -/
theorem actual_M22_fixed_from_prior_costs {c C WC M δ B₀ D:ℝ}
    (hc:0<c)(hcc:c≤C)(hWC:1≤WC)(hM:2≤M)(hWM:WC≤M)
    (hδ:0<δ)(hB₀:0≤B₀)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMW:2*commonBandLength c C≤M)(hMC:massConstant C*residence c C≤M)(hD:0≤D)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0)(hDeriv:∀x,|deriv (M22CapProfile WC f) x|≤D):
    ∃ P≥0, ∀ {n:ℕ}(hn:0<n){ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(B:Transport.Range X c C T)(hT:T≤1)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hUpper:∀ᵐx∂round n,X.weight x≤WC)
      (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)(hLaw:raw (ρ*W₀)=X.law)
      (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
      (hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGS:∀ᵐx∂round n,(G x=0∧dG x=0)∨1≤M*X.weight x)
      (hGW:∀ᵐx∂round n,(G x)^2≤M*X.weight x)
      {K K₂:ℝ}(hK:0≤K)(hK₂:0≤K₂)
      (hMass:(X.law univ).toReal≤K)
      (hFBase:(∑i∈X.indices,X.c i*∫x,componentFisherBase (X.component i) x∂weighted ρ)≤K)
      (hDBase:(∑i∈X.indices,X.c i*(X.component i).M^2*
        ∫x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x∂round n)≤s*K)
      (hGrad:commonScaleGradientBudget B≤ENNReal.ofReal K)
      (hAngle:∀h∈Ioc (0:ℝ) 1,
        mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X ((M22CapProfile WC f)^2))+
        mixedTime T h (RoundNormal.angularIHat n hn ρ A) W₀ W₀ (commonScaleFactor X ((M22CapProfile WC f)^2))
          ≤ENNReal.ofReal (s*K))
      (hTensor:∀h∈Ioc (0:ℝ) 1, ∃ Z:CommonOrderSquareTensorData (T:=T) (h:=h) X (M22CapProfile WC f),‖Z.total‖^2≤s*K)
      (hE:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let F₀:=actualM22Target u M
      (⨆ h:{h:ℝ//h∈Ioc 0 1},
        (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h.val*t) ρ A
          (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n∂logTime T)+
        ENNReal.ofReal s⁻¹*(mixedTime T h.val (RoundNormal.angularI n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))+
          mixedTime T h.val (RoundNormal.angularIHat n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))))
        ≤ ENNReal.ofReal (P*(K+K₂)):=by
  obtain ⟨D₂,hD₂,hTrace⟩:=actual_M22_single_accumulated_trace hc hcc
  let H:=commonBandLength c C
  let F:=2*H+8*D^2
  let U:=transportConstant C*residence c C
  let A:=1+H*WC+F+2*(U*F+D₂)
  let b:=4*M+4*M*H+4*M*massConstant C*residence c C*H+8*M*H+M^2+M*δ⁻¹+4*δ⁻¹*M^2
  let d:=2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2
  let V:=WC*((1+3*δ)*(b+d)+comparisonCost 1 1 c C*M)
  have hC:=hc.trans_le hcc
  have hWC0:=zero_le_one.trans hWC
  have hM0:0≤M:=by linarith
  have hH:0≤H:=commonBandLength_nonneg hc hcc
  have hRes:=residence_nonneg hc hcc
  have hU:0≤U:=by unfold U transportConstant massConstant;positivity
  have hF0:0≤F:=by unfold F;positivity
  have hA:1≤A:=by unfold A;linarith only [mul_nonneg hH hWC0,hF0,mul_nonneg (by norm_num:0≤(2:ℝ)) (add_nonneg (mul_nonneg hU hF0) hD₂)]
  have hA0:0≤A:=zero_le_one.trans hA
  have hV0:0≤V:=by unfold V b d comparisonCost restrictedCoeff mixedFactor massConstant;positivity
  refine ⟨V*A,mul_nonneg hV0 hA0,?_⟩
  intro n hn ρ G AA dG s T p pair X B hT hSmall hUpper W₀ hW₀ hW hLaw Wg hWg hG hGB hGS hGW
    K K₂ hK hK₂ hMass hFBase hDBase hGrad hAngle hTensor hE u F₀
  have hs:=B.hs
  let f' := M22CapProfile WC f
  have hf':ContDiff ℝ ∞ f':=M22CapProfile_smooth hf
  have hfC':HasCompactSupport f':=M22CapProfile_compact hfC
  have hF':∀x,|f' x|≤1:=M22CapProfile_bound hWC hF
  have hSupp':∀x∉Icc c C,f' x=0:=M22CapProfile_support hSupp
  obtain ⟨J⟩:=exists_actual_M22_cap_profile_jet B hWC hUpper hf hfC hF hSupp
  have hFisher:actualP31CommonFisher (fun _ : ℕ=>X) (i:=0) J≤ENNReal.ofReal (F*K):=by
    refine (actual_P31_common_jet_fisher_time B hf' hfC' hF' hSupp' hDeriv J).trans ?_
    apply (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hFBase)) (mul_le_mul' le_rfl hGrad)).trans_eq
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
      ←ENNReal.ofReal_mul (by positivity:0≤2*commonBandLength c C),
      ←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),
      ←ENNReal.ofReal_mul (by positivity:0≤8*D^2),←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold F H
    ring
  have hSource:sourceCost X T (actualP31CommonDerivative J)≤ENNReal.ofReal (F*K):=
    (actual_common_P31_derivative_cost B hF' J).2.2.trans hFisher
  have hDef:(∫⁻t,∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (J.val t) AA x)∂round n∂logTime T)≤
      ENNReal.ofReal (H*WC*(s*K)):=
    (actual_M22_common_jet_defect_time_cap B hF' hWC0 hUpper J).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDBase (mul_nonneg hH hWC0)))
  have hK' : K≤A*K:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hK
  have hAF:F≤A:=by unfold A;linarith only [mul_nonneg hH hWC0,mul_nonneg (by norm_num:0≤(2:ℝ)) (add_nonneg (mul_nonneg hU hF0) hD₂)]
  have hAD:H*WC≤A:=by unfold A;linarith only [hF0,mul_nonneg (by norm_num:0≤(2:ℝ)) (add_nonneg (mul_nonneg hU hF0) hD₂)]
  have hAT:2*(U*F+D₂)≤A:=by unfold A;linarith only [mul_nonneg hH hWC0,hF0]
  apply iSup_le
  intro h
  obtain ⟨Z,hZ⟩:=hTensor h.val h.property
  have hTrace':(∫x,X.weight x*⟪AA x (roundH2Gradient (∫t,actualP31CommonGraph J h.val t∂logTime T) x),
      roundH2Gradient (∫t,actualP31CommonGraph J h.val t∂logTime T) x⟫_ℝ∂weighted ρ)≤A*K:=by
    have hB:=hTrace hn X B hT hSmall W₀ hW₀ hW hf'.continuous hF'
      (fun v hv=>by by_contra hs;exact hv (hSupp' v hs)) J h.property hK (mul_nonneg hF0 hK)
      (fun β hβ=>(le_add_self).trans (hAngle β hβ)) hSource
    have hPow:h.val^(49/100:ℝ)≤1:=Real.rpow_le_one h.property.1.le h.property.2 (by norm_num)
    refine hB.trans ((mul_le_of_le_one_right (by positivity) hPow).trans ?_)
    change 2*(U*(F*K)+D₂*K)≤A*K
    calc
      _=(2*(U*F+D₂))*K:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hAT hK
  have hR:=actual_common_M22_fixed_uniform_cost_row hWC J W₀ hW₀ hW hLaw hf hfC hF hSupp
    hD hDeriv hUpper h.property hT Z hδ hB₀ hM hWM hB₁ hB₂ hMW hMC Wg hWg hG hGB hGS hGW
    (mul_nonneg hA0 hK) hK₂ (hZ.trans (mul_le_mul_of_nonneg_left hK' hs.le))
    (hDef.trans (ENNReal.ofReal_le_ofReal (by
      rw [show H*WC*(s*K)=s*((H*WC)*K) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAD hK) hs.le)))
    (hMass.trans hK') (hFisher.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAF hK)))
    ((le_self_add).trans ((hAngle h.val h.property).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK' hs.le)))) hTrace' hE
  refine hR.trans (ENNReal.ofReal_le_ofReal ?_)
  change V*(A*K+K₂)≤(V*A)*(K+K₂)
  have hK₂':K₂≤A*K₂:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hK₂
  have hAdd:A*K+K₂≤A*(K+K₂):=by rw [mul_add];exact add_le_add le_rfl hK₂'
  exact (mul_le_mul_of_nonneg_left hAdd hV0).trans_eq (mul_assoc V A (K+K₂)).symm
end YauGap.Recovery
