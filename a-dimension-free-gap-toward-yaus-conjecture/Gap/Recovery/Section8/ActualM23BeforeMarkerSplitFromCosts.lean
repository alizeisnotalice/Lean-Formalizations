module
public import Gap.Recovery.Section8.M23SplitFinalAlgebra
public import Gap.Recovery.Section8.ActualM23BeforeAssembly
public import Gap.Recovery.Section8.ActualM20VectorEndpointSplit
public import Gap.Recovery.Section8.M23BeforeMarkerSplitCosts
public import Gap.Recovery.Section8.ActualM23BeforeSmallUniform
public import Gap.Recovery.Section8.ActualM23BeforeVectorMarker
public import Gap.Recovery.Section8.ActualM23GeneralIntegratedGraphValue
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
set_option maxHeartbeats 4500000 in
theorem actual_M23_before_marker_split_from_costs {c C M₀ M B₀ δ:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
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
      (G:ℝ→Lp ℝ 2 (weighted ρ))(hG:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,|G t x|≤B₀)
      (hGW:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,(G t x)^2≤M*Q.weight x)
      (F:ℝ→Amb n→ℝ)(Z:ℝ→Amb n→Amb n)(hF:Measurable (Function.uncurry F))(hZ:Measurable (Function.uncurry Z))
      (hFC:∀ᵐt∂logTime T,Charge (fun x=>(F t x)^2))
      (hRep:∀ᵐt∂logTime T,let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (G t)
        (roundH2Value u : Amb n→ℝ)=ᵐ[round n]F t ∧ (roundH2Gradient u : Amb n→Amb n)=ᵐ[round n]Z t)
      (hAngle:∀β∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v β t x)∂weighted ρ∂logTime T)≤ENNReal.ofReal (s*K))
      (hWedge:∀β∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A (J.v t) x (Z t x))∂round n∂logTime T)≤ENNReal.ofReal K),
      let L t:=roundH2Gradient (J.graph B h t)
      (∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*⟪A x (L t x),L t x⟫_ℝ)∂weighted ρ∂logTime T)+
      ENNReal.ofReal s*(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (L t x)‖^2)∂round n∂logTime T)≤
      ENNReal.ofReal (2*D*h^(49/100:ℝ)*(K+K₁))+
        16*(1+ENNReal.ofReal δ⁻¹)*
        (ENNReal.ofReal (M*(4*massConstant (C*Real.exp L₀)/(1-Real.exp (-1)))+16*δ*B₀^2)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂):=by
  obtain ⟨D₁,hD₁,hMain⟩:=actual_M23_before_assembly hc hcc hM₀
  let D₂:=M*transportConstant C+16*δ*B₀^2*traceConstant C
  have hD₂:0≤D₂:=by
    have hC:=hc.trans_le hcc
    have hT₀:=traceConstant_nonneg (hc.le.trans hcc)
    have hC₀:0≤transportConstant C:=by unfold transportConstant massConstant;positivity
    unfold D₂;positivity
  let D:=2*D₁+8*(1+δ⁻¹)*D₂
  have hD:0≤D:=by positivity
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair ι Q B J dg hdg hWeak hBand hFin hSmall hT h K K₁ hh hU hK hK₁ Y₁ Y₂ hY₁ hY₂ hB₁ hB₂ hF₁ hF₂ hSplit hCost L₀ hL₀ B' N hN hDual G hG hGW F Z hF hZ hFC hRep hAngle hWedge L
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let Y:=M23GeneralDerivative A dg
  let b:=stdOrthonormalBasis ℝ (RoundBivector n)
  let V r t:=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) τ (M20Component b Y j t) x)
  let V₁ r t:=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) τ (M20Component b Y₁ j t) x)
  let V₂ r t:=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) τ (M20Component b Y₂ j t) x)
  let P:=ENNReal.ofReal (D₂*h^(49/100:ℝ)*K₁)
  have hTr₁(r:ℝ)(hr:r∈Ioc 0 h):
      (∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*‖V₁ r t x‖^2)∂τ∂logTime T)≤P ∧
      (∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V₁ r t x‖^2)∂round n∂logTime T)≤(ENNReal.ofReal (δ*s))⁻¹*P:=by
    have hr':r∈Ioc (0:ℝ) 1:=⟨hr.1,hr.2.trans hh.2⟩
    have hb:=actual_M23_before_vector_marker B hr' hδ hM hB₀ b hY₁ hB₁ hF₁ G hG hGW F Z hF hZ hRep
    have hR:r^(49/100:ℝ)≤h^(49/100:ℝ):=Real.rpow_le_rpow hr.1.le hr.2 (by norm_num)
    have hP:ENNReal.ofReal (D₂*r^(49/100:ℝ))*sourceCost Q T Y₁≤P:=by
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR hD₂)) hCost).trans_eq ?_
      rw [←ENNReal.ofReal_mul (mul_nonneg hD₂ (Real.rpow_nonneg hh.1.le _))]
    have hbbb:ENNReal.ofReal (D₂*r^(49/100:ℝ))*sourceCost Q T Y₁≤P:=hP
    have hbm:Measurable (fun t=>((∫⁻x,ENNReal.ofReal ((F t x)^2*‖V₁ r t x‖^2)∂τ))):=by
      have hVm:Measurable (Function.uncurry (V₁ r)):=by
        unfold V₁ M23ComponentsValue
        apply Finset.measurable_sum
        intro j hj
        exact ((M20_scalar_heat_joint pair r (M20Component.measurable b hY₁ j)).const_mul s⁻¹).smul (measurable_const : Measurable (fun _ : ℝ×Amb n=>b j))
      exact ((hF.pow_const 2).mul (hVm.norm.pow_const 2)).ennreal_ofReal.lintegral_prod_right'
    change (∫⁻t,((∫⁻x,ENNReal.ofReal ((F t x)^2*‖V₁ r t x‖^2)∂τ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V₁ r t x‖^2)∂round n))∂logTime T)≤ENNReal.ofReal (D₂*r^(49/100:ℝ))*sourceCost Q T Y₁ at hb
    rw [lintegral_add_left hbm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
    constructor
    · exact le_trans le_self_add (hb.trans hP)
    · have hp:=le_trans le_add_self (hb.trans hP)
      have hδs:ENNReal.ofReal (δ*s)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hδ B.hs)
      have hpp:=mul_le_mul' (le_rfl (a:=(ENNReal.ofReal (δ*s))⁻¹)) hp
      rw [←mul_assoc,ENNReal.inv_mul_cancel hδs ENNReal.ofReal_ne_top,one_mul] at hpp
      exact hpp
  let R:=ENNReal.ofReal (M*(4*massConstant (C*Real.exp L₀)/(1-Real.exp (-1)))+16*δ*B₀^2)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂
  have hVm (r:ℝ):Measurable (Function.uncurry (V₁ r)):=by
    unfold V₁ M23ComponentsValue;apply Finset.measurable_sum;intro j hj
    exact ((M20_scalar_heat_joint pair r (M20Component.measurable b hY₁ j)).const_mul s⁻¹).smul (measurable_const : Measurable (fun _ : ℝ×Amb n=>b j))
  have hTr₂(r:ℝ)(hr:r∈Ioc 0 h):
      (∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*‖V₂ r t x‖^2)∂τ∂logTime T)≤R ∧
      (∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V₂ r t x‖^2)∂round n∂logTime T)≤(ENNReal.ofReal (δ*s))⁻¹*R:=by
    have hr':r∈Ioc (0:ℝ) 1:=⟨hr.1,hr.2.trans hh.2⟩
    have hb:=actual_M23_before_small_uniform B hr' hL₀ B' hδ hM hB₀ b hY₂ hB₂ hF₂ N hN hDual G hG hGW F Z hF hZ hRep
    have hbm:Measurable (fun t=>((∫⁻x,ENNReal.ofReal ((F t x)^2*‖V₂ r t x‖^2)∂τ))):=by
      have hVm:Measurable (Function.uncurry (V₂ r)):=by
        unfold V₂ M23ComponentsValue
        apply Finset.measurable_sum
        intro j hj
        exact ((M20_scalar_heat_joint pair r (M20Component.measurable b hY₂ j)).const_mul s⁻¹).smul (measurable_const : Measurable (fun _ : ℝ×Amb n=>b j))
      exact ((hF.pow_const 2).mul (hVm.norm.pow_const 2)).ennreal_ofReal.lintegral_prod_right'
    change (∫⁻t,((∫⁻x,ENNReal.ofReal ((F t x)^2*‖V₂ r t x‖^2)∂τ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V₂ r t x‖^2)∂round n))∂logTime T)≤R at hb
    rw [lintegral_add_left hbm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
    constructor
    · exact le_trans le_self_add hb
    · have hp:=le_trans le_add_self hb
      have hδs:ENNReal.ofReal (δ*s)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hδ B.hs)
      have hpp:=mul_le_mul' (le_rfl (a:=(ENNReal.ofReal (δ*s))⁻¹)) hp
      rw [←mul_assoc,ENNReal.inv_mul_cancel hδs ENNReal.ofReal_ne_top,one_mul] at hpp
      exact hpp
  have hTr(r:ℝ)(hr:r∈Ioc 0 h):
      (∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*‖V r t x‖^2)∂τ∂logTime T)≤2*(P+R) ∧
      (∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V r t x‖^2)∂round n∂logTime T)≤(ENNReal.ofReal (δ*s))⁻¹*(2*(P+R)):=by
    have hr':r∈Ioc (0:ℝ) 1:=⟨hr.1,hr.2.trans hh.2⟩
    have hs:=actual_M20_vector_endpoint_split B hr' b hY₁ hY₂ hB₁ hB₂ hF₁ hF₂ hSplit
    have hB:=m23_before_marker_split_costs (τ:=τ) (μ:=round n) hF hZ (hVm r) hs (withDensity_absolutelyContinuous _ _)
    refine ⟨hB.1.trans (mul_le_mul' le_rfl (add_le_add (hTr₁ r hr).1 (hTr₂ r hr).1)),?_⟩
    refine hB.2.trans ((mul_le_mul' le_rfl (add_le_add (hTr₁ r hr).2 (hTr₂ r hr).2)).trans_eq ?_)
    rw [←mul_add, mul_left_comm]
  have hTan:∀ᵐt∂logTime T,∀ᵐx∂round n,⟪Z t x,x⟫_ℝ=0:=by
    filter_upwards [hRep] with t ht
    filter_upwards [ht.2,volumeHOne_gradient_tangent hn (roundDomain_volumeHOne ((weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (G t)))] with x hx hy
    rw [←hx];exact hy
  have hA:=hMain hn Q B J hdg hWeak hBand hFin hSmall hT hh hU hK (hF.pow_const 2) hFC hZ hTan hAngle hWedge (2*(P+R)) ((ENNReal.ofReal (δ*s))⁻¹*(2*(P+R))) hTr
  exact (add_le_add hA.1 hA.2).trans (M23_split_final_algebra B.hs hδ hD₁ hD₂ hh.1.le hK hK₁ R)
end YauGap.Recovery
