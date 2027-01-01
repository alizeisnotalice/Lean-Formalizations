module
public import Gap.Recovery.Section8.M23SplitFinalAlgebra
public import Gap.Recovery.Section8.ActualM23GeneralFixedAssembly
public import Gap.Recovery.Section8.ActualM20VectorAccumSplit
public import Gap.Recovery.Section8.M23WeightedNormSplit
public import Gap.Recovery.Section8.M23FixedSmallUniformAlgebra
public import Gap.Recovery.ActualM22TargetExact
public import Gap.Recovery.Section8.ActualM23GeneralIntegratedGraphValue
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
set_option maxHeartbeats 4500000 in
theorem actual_M23_fixed_marker_split_from_costs {c C M₀ M B₀ δ:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M):
    ∃ D≥0,∃ D₃>0,∀ {n:ℕ}(hn:0<n){ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K K₁:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK:0≤K)(hK₁:0≤K₁)
      {Y₁ Y₂:ℝ→Amb n→RoundBivector n}
      (hY₁:Measurable (Function.uncurry Y₁))(hY₂:Measurable (Function.uncurry Y₂))
      (hB₁:centralSource Q c C T Y₁)(hB₂:centralSource Q c C T Y₂)
      (hF₁:sourceCost Q T Y₁≠⊤)(hF₂:sourceCost Q T Y₂≠⊤)
      (hSplit:∀ᵐt∂logTime T,M23GeneralDerivative A dg t=ᵐ[weighted ρ]Y₁ t+Y₂ t)
      (hCost:sourceCost Q T Y₁≤ENNReal.ofReal K₁)
      {L₀:ℝ}(hL₀:0≤L₀)(B':Transport.Range Q (c*Real.exp (-L₀)) (C*Real.exp L₀) T)
      (N:(Fin (Module.finrank ℝ (RoundBivector n)))→ℝ→ℝ)
      (hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
      (hDual:∀j,∀ᵐt∂logTime T,0≤N j t∧DualBound t (ρ*M20Component (stdOrthonormalBasis ℝ (RoundBivector n)) Y₂ j t) (N j t))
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
      ENNReal.ofReal (2*D*h^(49/100:ℝ)*(K+K₁))+
      16*(1+ENNReal.ofReal δ⁻¹)*
        (ENNReal.ofReal (2*M*M20NearConstant c C 1 L₀+4*δ*B₀^2*D₃)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal (2*M*residence c C)*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂):=by
  obtain ⟨D₁,hD₁,hMain⟩:=actual_M23_general_fixed_assembly hc hcc hM₀
  obtain ⟨D₂,hD₂,hTransport⟩:=actual_M23_transport_marker_uniform hc hcc hM hB₀ hδ
  obtain ⟨D₃,hD₃,hSm⟩:=actual_M23_transport_marker_small hc hcc hM hB₀ hδ
  let D:=2*D₁+8*(1+δ⁻¹)*D₂
  have hD:0≤D:=by positivity
  refine ⟨D,hD,D₃,hD₃,?_⟩
  intro n hn ρ G A dG s T p pair ι Q B J dg hdg hWeak hBand hFin hSmall hT h K K₁ hh hU hK hK₁ Y₁ Y₂ hY₁ hY₂ hB₁ hB₂ hF₁ hF₂ hSplit hCost L₀ hL₀ B' N hN hDual Wg hWg hG hGB hGW hAngle hWedge u L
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
  let V₁ r:=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y₁ j))
  let V₂ r:=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y₂ j))
  let P:=ENNReal.ofReal (D₂*h^(49/100:ℝ)*K₁)
  have hTr₁(r:ℝ)(hr:r∈Ioc 0 h):
      (∫⁻x,ENNReal.ofReal (F x*‖V₁ r x‖^2)∂τ)≤P ∧
      (∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V₁ r x‖^2)∂round n)≤(ENNReal.ofReal (δ*s))⁻¹*P:=by
    have hr':r∈Ioc (0:ℝ) 1:=⟨hr.1,hr.2.trans hh.2⟩
    have hU':2*(1+r)*T≤Q.U:=le_trans (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hr.2 1) (by norm_num)) B.hT.le) hU
    have hb:=hTransport hn Q B hT hr' hU' b hY₁ hB₁ hF₁ Wg hGB' hGW'
    have hR:r^(49/100:ℝ)≤h^(49/100:ℝ):=Real.rpow_le_rpow hr.1.le hr.2 (by norm_num)
    have hP:ENNReal.ofReal (D₂*r^(49/100:ℝ))*sourceCost Q T Y₁≤P:=by
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR hD₂)) hCost).trans_eq ?_
      rw [←ENNReal.ofReal_mul (mul_nonneg hD₂ (Real.rpow_nonneg hh.1.le _))]
    have hEq:(∫⁻x,ENNReal.ofReal (F x*‖V₁ r x‖^2)∂τ)=∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*‖V₁ r x‖^2)∂τ:=by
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
  let R:=ENNReal.ofReal (2*M*M20NearConstant c C 1 L₀+4*δ*B₀^2*D₃)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal (2*M*residence c C)*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂
  have hVm(r:ℝ):Measurable (V₁ r):=by
    unfold V₁ M23ComponentsValue
    apply Finset.measurable_sum
    intro j hj
    have hv:Measurable (Transport.projected s r T ρ (M20Component b Y₁ j)):=by
      unfold Transport.projected
      exact ((M20_scalar_heat_joint pair r (M20Component.measurable b hY₁ j)).stronglyMeasurable.integral_prod_left'.measurable).const_mul s⁻¹
    exact hv.smul measurable_const
  have hTr₂(r:ℝ)(hr:r∈Ioc 0 h):
      (∫⁻x,ENNReal.ofReal (F x*‖V₂ r x‖^2)∂τ)≤R ∧
      (∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V₂ r x‖^2)∂round n)≤(ENNReal.ofReal (δ*s))⁻¹*R:=by
    have hr':r∈Ioc (0:ℝ) 1:=⟨hr.1,hr.2.trans hh.2⟩
    have hU':2*(1+r)*T≤Q.U:=le_trans (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hr.2 1) (by norm_num)) B.hT.le) hU
    have hb:=hSm hn Q B hT hr' hU' hL₀ B' b hY₂ hB₂ hF₂ N hN hDual Wg hGB' hGW'
    have hP:=M23_fixed_small_uniform_algebra (B₀:=B₀) (L:=L₀) (d:=∑j,∫t,(N j t)^2∂logTime T) hc hcc B.hs hM hδ (Finset.sum_nonneg fun j _=>integral_nonneg fun _=>sq_nonneg _) hD₃.le hr' (sourceCost Q T Y₂)
    have hcost:(∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*‖V₂ r x‖^2)∂τ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V₂ r x‖^2)∂round n)≤R:=hb.trans hP
    have hEq:(∫⁻x,ENNReal.ofReal (F x*‖V₂ r x‖^2)∂τ)=∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*‖V₂ r x‖^2)∂τ:=by
      apply lintegral_congr_ae
      filter_upwards [hF'] with x hx
      rw [hx]
    constructor
    · rw [hEq];exact le_trans le_self_add hcost
    · have hp:=le_trans le_add_self hcost
      have hδs:ENNReal.ofReal (δ*s)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hδ B.hs)
      have hpp:=mul_le_mul' (le_rfl (a:=(ENNReal.ofReal (δ*s))⁻¹)) hp
      rw [←mul_assoc,ENNReal.inv_mul_cancel hδs ENNReal.ofReal_ne_top,one_mul] at hpp
      exact hpp
  have hTr(r:ℝ)(hr:r∈Ioc 0 h):
      (∫⁻x,ENNReal.ofReal (F x*‖V r x‖^2)∂τ)≤2*(P+R) ∧
      (∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V r x‖^2)∂round n)≤(ENNReal.ofReal (δ*s))⁻¹*(2*(P+R)):=by
    have hr':r∈Ioc (0:ℝ) 1:=⟨hr.1,hr.2.trans hh.2⟩
    have hU':2*(1+r)*T≤Q.U:=le_trans (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hr.2 1) (by norm_num)) B.hT.le) hU
    have hs:=actual_M20_vector_accum_split B hT hr' hU' b (M23GeneralDerivative_measurable pair hdg) hY₁ hY₂ hB₁ hB₂ hF₁ hF₂ hSplit
    have hF₀:∀ᵐx∂τ,0≤F x:=pair.2.2.1.2.1.mono fun x hx=>hF.pos x hx
    have hA:=m23_weighted_norm_split hF₀ (hF.meas.mul ((hVm r).norm.pow_const 2)).ennreal_ofReal ((withDensity_absolutelyContinuous _ _).ae_le hs)
    have hB:=m23_weighted_norm_split (μ:=round n) (a:=fun x=>‖Z x‖^2) (ae_of_all _ fun _=>sq_nonneg _) (((Lp.stronglyMeasurable Z).measurable.norm.pow_const 2).mul ((hVm r).norm.pow_const 2)).ennreal_ofReal hs
    refine ⟨hA.trans (mul_le_mul' le_rfl (add_le_add (hTr₁ r hr).1 (hTr₂ r hr).1)),?_⟩
    refine hB.trans ((mul_le_mul' le_rfl (add_le_add (hTr₁ r hr).2 (hTr₂ r hr).2)).trans_eq ?_)
    rw [←mul_add,mul_left_comm]
  have hA:=hMain hn Q B J hdg hWeak hBand hFin hSmall hT hh hU hK hF (Lp.stronglyMeasurable Z).measurable
    (volumeHOne_gradient_tangent hn (roundDomain_volumeHOne u)) hAngle hWedge (2*(P+R)) ((ENNReal.ofReal (δ*s))⁻¹*(2*(P+R))) hTr
  have hEq:(∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L x),L x⟫_ℝ)∂τ)=∫⁻x,ENNReal.ofReal (F x*⟪A x (L x),L x⟫_ℝ)∂τ:=by
    apply lintegral_congr_ae
    filter_upwards [hF'] with x hx
    rw [hx]
  rw [hEq]
  exact (add_le_add hA.1 hA.2).trans (M23_split_final_algebra B.hs hδ hD₁ hD₂ hh.1.le hK hK₁ R)
end YauGap.Recovery
