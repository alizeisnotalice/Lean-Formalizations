module
public import Gap.Recovery.Section8.ActualM23GeneralFixedAssembly
public import Gap.Recovery.ActualM22TargetExact
public import Gap.Recovery.Section8.ActualM23GeneralIntegratedGraphValue
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
set_option maxHeartbeats 4500000 in
theorem actual_M23_fixed_marker_from_costs {c C M₀ M B₀ δ:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K K₁:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK:0≤K)(hK₁:0≤K₁)
      (hCost:sourceCost Q T (M23GeneralDerivative A dg)≤ENNReal.ofReal K₁)
      (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGW:∀ᵐx∂weighted ρ,G x^2≤M*Q.weight x)
      (hAngle:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
       ∀β∈Ioc (0:ℝ) 1,(∫⁻t,ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) (actualM22Target u M) J.v β t)∂logTime T)≤ENNReal.ofReal (s*K))
      (hWedge:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
       ∀β∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A (J.v t) x (roundH2Gradient u x))∂round n∂logTime T)≤ENNReal.ofReal K),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let L:=roundH2Gradient (∫t,J.graph B h t∂logTime T)
      (∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L x),L x⟫_ℝ)∂weighted ρ)+
      ENNReal.ofReal s*(∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient u x) (L x)‖^2)∂round n)≤
      ENNReal.ofReal (D*h^(49/100:ℝ)*(K+K₁)):=by
  obtain ⟨D₁,hD₁,hMain⟩:=actual_M23_general_fixed_assembly hc hcc hM₀
  obtain ⟨D₂,hD₂,hTransport⟩:=actual_M23_transport_marker_uniform hc hcc hM hB₀ hδ
  let D:=2*D₁+8*(1+δ⁻¹)*D₂
  have hD:0≤D:=by positivity
  refine ⟨D,hD,?_⟩
  intro n hn ρ G A dG s T p pair ι Q B J dg hdg hWeak hBand hFin hSmall hT h K K₁ hh hU hK hK₁ hCost Wg hWg hG hGB hGW hAngle hWedge u L
  let τ:=weighted ρ
  let Y:=M23GeneralDerivative A dg
  let b:=stdOrthonormalBasis ℝ (RoundBivector n)
  let V r:=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
  let F:=actualM22Target u M
  let Z:=roundH2Gradient u
  have hF:=actualM22Target_charge u M
  have hF' : F=ᵐ[τ]fun x=>(roundH2Value u x)^2:=(withDensity_absolutelyContinuous _ _).ae_le (actual_M22_target_exact (pair:=pair) B.hs hδ hB₀ hBM Wg hWg hG hGB)
  have hGB':∀ᵐx∂τ,|Wg x|≤B₀:=by
    filter_upwards [hWg,(withDensity_absolutelyContinuous _ _).ae_le hGB] with x hx hy
    rw [hx];exact hy
  have hGW':∀ᵐx∂τ,(Wg x)^2≤M*Q.weight x:=by filter_upwards [hWg,hGW] with x hx hy;rw [hx];exact hy
  let P:=ENNReal.ofReal (D₂*h^(49/100:ℝ)*K₁)
  have hTr(r:ℝ)(hr:r∈Ioc 0 h):
      (∫⁻x,ENNReal.ofReal (F x*‖V r x‖^2)∂τ)≤P ∧
      (∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V r x‖^2)∂round n)≤(ENNReal.ofReal (δ*s))⁻¹*P:=by
    have hr':r∈Ioc (0:ℝ) 1:=⟨hr.1,hr.2.trans hh.2⟩
    have hU':2*(1+r)*T≤Q.U:=le_trans (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hr.2 1) (by norm_num)) B.hT.le) hU
    have hb:=hTransport hn Q B hT hr' hU' b (M23GeneralDerivative_measurable pair hdg) hBand hFin Wg hGB' hGW'
    have hR:r^(49/100:ℝ)≤h^(49/100:ℝ):=Real.rpow_le_rpow hr.1.le hr.2 (by norm_num)
    have hP:ENNReal.ofReal (D₂*r^(49/100:ℝ))*sourceCost Q T Y≤P:=by
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR hD₂)) hCost).trans_eq ?_
      rw [←ENNReal.ofReal_mul (mul_nonneg hD₂ (Real.rpow_nonneg hh.1.le _))]
    have hEq:(∫⁻x,ENNReal.ofReal (F x*‖V r x‖^2)∂τ)=∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*‖V r x‖^2)∂τ:=by
      apply lintegral_congr_ae
      filter_upwards [hF'] with x hx
      rw [hx]
    constructor
    · rw [hEq];exact le_trans le_self_add (hb.trans hP)
    · have hp:=le_trans le_add_self (hb.trans hP)
      have hδs:ENNReal.ofReal (δ*s)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hδ B.hs)
      have hpp:=mul_le_mul' (le_rfl (a:=(ENNReal.ofReal (δ*s))⁻¹)) hp
      rw [←mul_assoc,ENNReal.inv_mul_cancel hδs ENNReal.ofReal_ne_top,one_mul] at hpp
      exact hpp
  have hA:=hMain hn Q B J hdg hWeak hBand hFin hSmall hT hh hU hK hF (Lp.stronglyMeasurable Z).measurable
    (volumeHOne_gradient_tangent hn (roundDomain_volumeHOne u)) hAngle hWedge P ((ENNReal.ofReal (δ*s))⁻¹*P) hTr
  have hEq:(∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L x),L x⟫_ℝ)∂τ)=∫⁻x,ENNReal.ofReal (F x*⟪A x (L x),L x⟫_ℝ)∂τ:=by
    apply lintegral_congr_ae
    filter_upwards [hF'] with x hx
    rw [hx]
  rw [hEq]
  refine (add_le_add hA.1 hA.2).trans ?_
  have hInv:ENNReal.ofReal s*(ENNReal.ofReal (δ*s))⁻¹=ENNReal.ofReal δ⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (mul_pos hδ B.hs),←ENNReal.ofReal_mul B.hs.le]
    congr 1;field_simp [B.hs.ne',hδ.ne']
  have hAlg:8*P+ENNReal.ofReal (D₁*h^(49/100:ℝ)*K)+(8*ENNReal.ofReal s*((ENNReal.ofReal (δ*s))⁻¹*P)+ENNReal.ofReal (D₁*h^(49/100:ℝ)*K))=
      ENNReal.ofReal (2*D₁*h^(49/100:ℝ)*K+8*(1+δ⁻¹)*D₂*h^(49/100:ℝ)*K₁):=by
    have hP0:0≤D₂*h^(49/100:ℝ)*K₁:=mul_nonneg (mul_nonneg hD₂ (Real.rpow_nonneg hh.1.le _)) hK₁
    have hA0:0≤D₁*h^(49/100:ℝ)*K:=mul_nonneg (mul_nonneg hD₁ (Real.rpow_nonneg hh.1.le _)) hK
    have he:8*ENNReal.ofReal s*((ENNReal.ofReal (δ*s))⁻¹*P)=8*(ENNReal.ofReal δ⁻¹*P):=by
      rw [mul_assoc (8:ℝ≥0∞),←mul_assoc (ENNReal.ofReal s),hInv]
    rw [he]
    unfold P
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
    have h8:(8:ℝ≥0∞)=ENNReal.ofReal 8:=by norm_num
    rw [h8,←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ))]
    rw [←ENNReal.ofReal_add (mul_nonneg (by norm_num) hP0) hA0,
      ←ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr hδ.le) hP0)) hA0,
      ←ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) hP0) hA0) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr hδ.le) hP0)) hA0)]
    congr 1;ring
  rw [hAlg]
  apply ENNReal.ofReal_le_ofReal
  unfold D
  have hw:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.1.le _
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(8:ℝ)) (add_nonneg zero_le_one (inv_nonneg.mpr hδ.le))) hD₂) (mul_nonneg hw hK),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) hD₁) hw) hK₁]
end YauGap.Recovery
