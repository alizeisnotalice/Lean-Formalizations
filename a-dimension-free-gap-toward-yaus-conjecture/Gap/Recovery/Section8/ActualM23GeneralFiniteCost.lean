module
public import Gap.Recovery.Section8.ActualM23GeneralSplitBounds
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
theorem actual_M23_general_finite_cost (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
    (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
    (hT:T≤1){h:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(N:ℕ)
    {F:Amb n→ℝ}(hF:Charge F)
    {Z:Amb n→Amb n}(hZ:AEMeasurable Z (round n))(hTan:∀ᵐx∂round n,⟪Z x,x⟫_ℝ=0):
    let β:=shortDyadicFraction h N
    let H:=roundH2Gradient (∫t,M23GeneralTruncatedGraph B J h β t∂logTime T)
    let Y:=M23GeneralDerivative A dg
    let b:=stdOrthonormalBasis ℝ (RoundBivector n)
    let V(r:ℝ):=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
    let E(x:Amb n):=∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n (weighted ρ) A (J.g t) l x)∂logTime T
    ((∫⁻x,ENNReal.ofReal (F x*⟪A x (H x),H x⟫_ℝ)∂weighted ρ)≤
      ENNReal.ofReal (4*s^2)*((∫⁻x,ENNReal.ofReal (F x*‖V h x‖^2)∂weighted ρ)+(∫⁻x,ENNReal.ofReal (F x*‖V β x‖^2)∂weighted ρ))+
      2*(∫⁻x,ENNReal.ofReal (F x*roundBivectorStressQuad n A x (E x))∂weighted ρ)) ∧
    ((∫⁻x,ENNReal.ofReal (‖bivector (Z x) (H x)‖^2)∂round n)≤
      ENNReal.ofReal (4*s^2)*((∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V h x‖^2)∂round n)+(∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V β x‖^2)∂round n))+
      2*(∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Z x)) (E x)‖^2)∂round n)):=by
  intro β H Y b V E
  let τ:=weighted ρ
  have hSp:=actual_M23_general_split_bounds B J hdg hWeak hBand hFin hT hh hU N hTan
  have hVm(r:ℝ):Measurable (V r):=by
    unfold V M23ComponentsValue
    apply Finset.measurable_sum
    intro j hj
    have hm:Measurable (fun x=>∫t,integrateHeat (r*t) (weighted ρ) (M20Component b Y j t) x∂logTime T):=
      (M20_scalar_heat_joint pair r (M20Component.measurable b (M23GeneralDerivative_measurable pair hdg) j)).stronglyMeasurable.integral_prod_left'.measurable
    have h₀:Measurable (fun x => s⁻¹ * (∫t,integrateHeat (r*t) (weighted ρ) (M20Component b Y j t) x∂logTime T)):=hm.const_mul s⁻¹
    exact h₀.smul (measurable_const : Measurable (fun _ : Amb n => b j))
  have hF₀:∀ᵐx∂τ,0≤F x:=pair.2.2.1.2.1.mono fun x hx=>hF.pos x hx
  have hC:0≤4*s^2:=by positivity
  let C₀:=ENNReal.ofReal (4*s^2)
  let A₁(r:ℝ)(x:Amb n):ℝ≥0∞:=ENNReal.ofReal (F x*‖V r x‖^2)
  let A₂(x:Amb n):ℝ≥0∞:=ENNReal.ofReal (F x*roundBivectorStressQuad n A x (E x))
  let B₁(r:ℝ)(x:Amb n):ℝ≥0∞:=ENNReal.ofReal (‖Z x‖^2*‖V r x‖^2)
  let B₂(x:Amb n):ℝ≥0∞:=ENNReal.ofReal (‖bivector (sphereBivector n x (Z x)) (E x)‖^2)
  have hAm(r:ℝ):Measurable (A₁ r):=(hF.meas.mul ((hVm r).norm.pow_const 2)).ennreal_ofReal
  have hBm(r:ℝ):AEMeasurable (B₁ r) (round n):=((hZ.norm.pow_const 2).mul ((hVm r).aemeasurable.norm.pow_const 2)).ennreal_ofReal
  constructor
  · have hB:(∫⁻x,ENNReal.ofReal (F x*⟪A x (H x),H x⟫_ℝ)∂τ)≤∫⁻x,C₀*(A₁ h x+A₁ β x)+2*A₂ x∂τ:=by
      apply lintegral_mono_ae
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hSp,hF₀,pair.2.2.1.2.1] with x hx hFx hSphere
      have hSc:=mul_le_mul_of_nonneg_left hx.1 hFx
      have hQ:= (roundBivectorStressQuad_nonneg_le_norm hn pair hSphere (E x)).1
      refine (ENNReal.ofReal_le_ofReal hSc).trans_eq ?_
      have hEq:F x*(4*s^2*(‖V h x‖^2+‖V β x‖^2)+2*roundBivectorStressQuad n A x (E x))=
        (4*s^2)*(F x*‖V h x‖^2+F x*‖V β x‖^2)+2*(F x*roundBivectorStressQuad n A x (E x)):=by ring
      rw [hEq,ENNReal.ofReal_add (mul_nonneg hC (add_nonneg (mul_nonneg hFx (sq_nonneg _)) (mul_nonneg hFx (sq_nonneg _)))) (mul_nonneg (by norm_num) (mul_nonneg hFx hQ)),
        ENNReal.ofReal_mul hC,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_add (mul_nonneg hFx (sq_nonneg _)) (mul_nonneg hFx (sq_nonneg _))]
      simp only [ENNReal.ofReal_ofNat,C₀,A₁,A₂,B₁,B₂]
    refine hB.trans_eq ?_
    change (∫⁻x,C₀*(A₁ h x+A₁ β x)+2*A₂ x∂τ)=C₀*((∫⁻x,A₁ h x∂τ)+(∫⁻x,A₁ β x∂τ))+2*(∫⁻x,A₂ x∂τ)
    have hm:Measurable (fun x=>C₀*(A₁ h x+A₁ β x)):=(hAm h |>.add (hAm β)).const_mul C₀
    rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (hAm h),lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
  · have hB:(∫⁻x,ENNReal.ofReal (‖bivector (Z x) (H x)‖^2)∂round n)≤∫⁻x,C₀*(B₁ h x+B₁ β x)+2*B₂ x∂round n:=by
      apply lintegral_mono_ae
      filter_upwards [hSp] with x hx
      have hx':‖bivector (Z x) (H x)‖^2≤4*s^2*(‖Z x‖^2*‖V h x‖^2+‖Z x‖^2*‖V β x‖^2)+2*‖bivector (sphereBivector n x (Z x)) (E x)‖^2:=hx.2
      refine (ENNReal.ofReal_le_ofReal hx').trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg hC (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))) (mul_nonneg (by norm_num) (sq_nonneg _)),
        ENNReal.ofReal_mul hC,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp only [ENNReal.ofReal_ofNat,C₀,A₁,A₂,B₁,B₂]
    refine hB.trans_eq ?_
    change (∫⁻x,C₀*(B₁ h x+B₁ β x)+2*B₂ x∂round n)=C₀*((∫⁻x,B₁ h x∂round n)+(∫⁻x,B₁ β x∂round n))+2*(∫⁻x,B₂ x∂round n)
    have hm:AEMeasurable (fun x=>C₀*(B₁ h x+B₁ β x)) (round n):=(hBm h |>.add (hBm β)).const_mul C₀
    rw [lintegral_add_left' hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left' (hBm h),lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
end YauGap.Recovery
