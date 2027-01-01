module
public import Gap.Recovery.Section8.ActualM23GeneralFiniteCost
public import Gap.Recovery.Section8.ActualM23GeneralSingletonScore
public import Gap.Recovery.Section8.ActualM23GeneralCostLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
set_option maxHeartbeats 3600000 in
theorem actual_M23_general_fixed_assembly {c C M₀:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK:0≤K)
      {F:Amb n→ℝ}(hF:Charge F){Z:Amb n→Amb n}(hZ:Measurable Z)(hTan:∀ᵐx∂round n,⟪Z x,x⟫_ℝ=0)
      (hAngle:∀β∈Ioc (0:ℝ) 1,(∫⁻t,ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) F J.v β t)∂logTime T)≤ENNReal.ofReal (s*K))
      (hWedge:∀β∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A (J.v t) x (Z x))∂round n∂logTime T)≤ENNReal.ofReal K)
      (Ktr Kwe:ℝ≥0∞)
      (hTransport:∀r∈Ioc (0:ℝ) h,
        let Y:=M23GeneralDerivative A dg
        let b:=stdOrthonormalBasis ℝ (RoundBivector n)
        let V:=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
        (∫⁻x,ENNReal.ofReal (F x*‖V x‖^2)∂weighted ρ)≤Ktr ∧
        (∫⁻x,ENNReal.ofReal (‖Z x‖^2*‖V x‖^2)∂round n)≤Kwe),
      let L:=roundH2Gradient (∫t,J.graph B h t∂logTime T)
      (∫⁻x,ENNReal.ofReal (F x*⟪A x (L x),L x⟫_ℝ)∂weighted ρ)≤8*Ktr+ENNReal.ofReal (D*h^(49/100:ℝ)*K) ∧
      ENNReal.ofReal s*(∫⁻x,ENNReal.ofReal (‖bivector (Z x) (L x)‖^2)∂round n)≤8*ENNReal.ofReal s*Kwe+ENNReal.ofReal (D*h^(49/100:ℝ)*K):=by
  obtain ⟨D,hD,hScore⟩:=actual_M23_general_singleton_score hc hcc
  let D₀:=2*M₀^2*D
  have hD₀:0≤D₀:=by positivity
  refine ⟨D₀,hD₀,?_⟩
  intro n hn ρ A s T p pair ι Q B J dg hdg hWeak hBand hFin hSmall hT h K hh hU hK F hF Z hZ hTan hAngle hWedge Ktr Kwe hTransport L
  let Q₁:=ENNReal.ofReal (4*s^2)*(Ktr+Ktr)+2*ENNReal.ofReal (M₀^2*D*s^2*h^(49/100:ℝ)*K)
  let Q₂:=ENNReal.ofReal (4*s^2)*(Kwe+Kwe)+2*ENNReal.ofReal (M₀^2*D*s*h^(49/100:ℝ)*K)
  have hB(N:ℕ):let β:=shortDyadicFraction h N
      let H:=roundH2Gradient (∫t,M23GeneralTruncatedGraph B J h β t∂logTime T)
      (∫⁻x,ENNReal.ofReal (F x*⟪A x (H x),H x⟫_ℝ)∂weighted ρ)≤Q₁ ∧
      (∫⁻x,ENNReal.ofReal (‖bivector (Z x) (H x)‖^2)∂round n)≤Q₂:=by
    have hFinit:=actual_M23_general_finite_cost B J hdg hWeak hBand hFin hT hh hU N hF hZ.aemeasurable hTan
    have hS:=hScore hn Q B hSmall hM₀ J hF hZ hh hK hAngle hWedge N
    have hTh:=hTransport h ⟨hh.1,le_rfl⟩
    have hTβ:=hTransport (shortDyadicFraction h N) ⟨shortDyadicFraction_pos hh.1 N,shortDyadicFraction_le hh.1 N⟩
    exact ⟨hFinit.1.trans (add_le_add (mul_le_mul' le_rfl (add_le_add hTh.1 hTβ.1)) (mul_le_mul' le_rfl hS.1)),
      hFinit.2.trans (add_le_add (mul_le_mul' le_rfl (add_le_add hTh.2 hTβ.2)) (mul_le_mul' le_rfl hS.2))⟩
  have hMain:=actual_M23_general_cost_limit B J hT hh hF hZ.aemeasurable hB
  have hs₂:0<s^2:=sq_pos_of_pos B.hs
  have hEq₁:ENNReal.ofReal (s⁻¹^2)*ENNReal.ofReal (4*s^2)=4:=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    have he:s⁻¹^2*(4*s^2)=4:=by field_simp [B.hs.ne']
    rw [he];norm_num
  have hEq₂:ENNReal.ofReal (s⁻¹^2)*2*ENNReal.ofReal (M₀^2*D*s^2*h^(49/100:ℝ)*K)=ENNReal.ofReal (D₀*h^(49/100:ℝ)*K):=by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity)]
    congr 1;unfold D₀;field_simp [B.hs.ne']
  have hEq₃:ENNReal.ofReal s*ENNReal.ofReal (s⁻¹^2)*2*ENNReal.ofReal (M₀^2*D*s*h^(49/100:ℝ)*K)=ENNReal.ofReal (D₀*h^(49/100:ℝ)*K):=by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul B.hs.le,←ENNReal.ofReal_mul (mul_nonneg B.hs.le (sq_nonneg _)),←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg B.hs.le (sq_nonneg _)) (by norm_num:0≤(2:ℝ)))]
    congr 1;unfold D₀;field_simp [B.hs.ne']
  constructor
  · refine hMain.1.trans_eq ?_
    unfold Q₁
    rw [mul_add,←mul_assoc,hEq₁,←mul_assoc,hEq₂,←two_mul,←mul_assoc]
    norm_num
  · refine (mul_le_mul' le_rfl hMain.2).trans_eq ?_
    unfold Q₂
    rw [←mul_assoc,mul_add,←mul_assoc,←mul_assoc,hEq₃]
    have he:ENNReal.ofReal s*ENNReal.ofReal (s⁻¹^2)*ENNReal.ofReal (4*s^2)=4*ENNReal.ofReal s:=by
      rw [mul_assoc,hEq₁,mul_comm]
    rw [he,←two_mul]
    ring
end YauGap.Recovery
