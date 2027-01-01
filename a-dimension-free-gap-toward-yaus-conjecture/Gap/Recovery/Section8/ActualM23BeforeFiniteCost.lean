module
public import Gap.Recovery.Section8.ActualM23BeforeFiniteRow
public import Gap.Recovery.Section8.ActualM23FixedM22Readout
public import Gap.Recovery.Section8.ActualM23TransportMarkerUniform
public import Gap.Recovery.Section10.PhaseWedgeTensorMeas
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 3000000 in
theorem actual_M23_before_finite_cost (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
    (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
    {h:ℝ}(hh:h∈Ioc 0 1)(N:ℕ)
    {F:ℝ→Amb n→ℝ}(hF:Measurable (Function.uncurry F))(hF₀:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,0≤F t x)
    {Z:ℝ→Amb n→Amb n}(hZ:Measurable (Function.uncurry Z))(hTan:∀ᵐt∂logTime T,∀ᵐx∂round n,⟪Z t x,x⟫_ℝ=0):
    let β:=shortDyadicFraction h N
    let H t:=gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.g t z) y)
    let Y:=M23GeneralDerivative A dg
    let b:=stdOrthonormalBasis ℝ (RoundBivector n)
    let V(r t:ℝ):=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) (weighted ρ) (M20Component b Y j t) x)
    let E(t:ℝ)(x:Amb n):=∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n (weighted ρ) A (J.g t) l x
    ((∫⁻t,∫⁻x,ENNReal.ofReal (F t x*⟪A x (H t x),H t x⟫_ℝ)∂weighted ρ∂logTime T)≤
      ENNReal.ofReal (4*s^2)*((∫⁻t,∫⁻x,ENNReal.ofReal (F t x*‖V h t x‖^2)∂weighted ρ∂logTime T)+(∫⁻t,∫⁻x,ENNReal.ofReal (F t x*‖V β t x‖^2)∂weighted ρ∂logTime T))+
      2*(∫⁻t,∫⁻x,ENNReal.ofReal (F t x*roundBivectorStressQuad n A x (E t x))∂weighted ρ∂logTime T)) ∧
    ((∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (H t x)‖^2)∂round n∂logTime T)≤
      ENNReal.ofReal (4*s^2)*((∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V h t x‖^2)∂round n∂logTime T)+(∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V β t x‖^2)∂round n∂logTime T))+
      2*(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Z t x)) (E t x)‖^2)∂round n∂logTime T)):=by
  intro β H Y b V E
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hRow:=actual_M23_before_finite_row B J hdg hWeak hBand hFin hh N hF hF₀ hZ hTan
  let A₁(r:ℝ)(t:ℝ):=∫⁻x,ENNReal.ofReal (F t x*‖V r t x‖^2)∂τ
  let A₂(t:ℝ):=∫⁻x,ENNReal.ofReal (F t x*roundBivectorStressQuad n A x (E t x))∂τ
  let B₁(r:ℝ)(t:ℝ):=∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V r t x‖^2)∂round n
  let B₂(t:ℝ):=∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Z t x)) (E t x)‖^2)∂round n
  let C₀:=ENNReal.ofReal (4*s^2)
  have hVm(r:ℝ):Measurable (Function.uncurry (V r)):=by
    unfold V M23ComponentsValue
    apply Finset.measurable_sum
    intro j hj
    have hm:Measurable (fun q:ℝ×Amb n=>s⁻¹*integrateHeat (r*q.1) (weighted ρ) (M20Component b Y j q.1) q.2):=
      (M20_scalar_heat_joint pair r (M20Component.measurable b (M23GeneralDerivative_measurable pair hdg) j)).const_mul s⁻¹
    exact hm.smul (measurable_const : Measurable (fun _ : ℝ×Amb n => b j))
  have hAm(r:ℝ):Measurable (A₁ r):=(hF.mul ((hVm r).norm.pow_const 2)).ennreal_ofReal.lintegral_prod_right'
  have hBm(r:ℝ):Measurable (B₁ r):=((hZ.norm.pow_const 2).mul ((hVm r).norm.pow_const 2)).ennreal_ofReal.lintegral_prod_right'
  constructor
  · refine (lintegral_mono_ae (hRow.mono fun t ht=>ht.1)).trans_eq ?_
    change (∫⁻t,C₀*(A₁ h t+A₁ β t)+2*A₂ t∂μ)=C₀*((∫⁻t,A₁ h t∂μ)+(∫⁻t,A₁ β t∂μ))+2*(∫⁻t,A₂ t∂μ)
    have hm:Measurable (fun t=>C₀*(A₁ h t+A₁ β t)):=(hAm h |>.add (hAm β)).const_mul C₀
    rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (hAm h),lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
  · refine (lintegral_mono_ae (hRow.mono fun t ht=>ht.2)).trans_eq ?_
    change (∫⁻t,C₀*(B₁ h t+B₁ β t)+2*B₂ t∂μ)=C₀*((∫⁻t,B₁ h t∂μ)+(∫⁻t,B₁ β t∂μ))+2*(∫⁻t,B₂ t∂μ)
    have hm:Measurable (fun t=>C₀*(B₁ h t+B₁ β t)):=(hBm h |>.add (hBm β)).const_mul C₀
    rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (hBm h),lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
end YauGap.Recovery
