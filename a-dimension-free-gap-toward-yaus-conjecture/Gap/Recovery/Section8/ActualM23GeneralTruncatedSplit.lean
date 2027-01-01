module
public import Gap.Recovery.Section8.ActualM23GeneralGradientIntegral
public import Gap.Recovery.Section8.ActualM23GeneralAnnulusFields
public import Gap.Recovery.Section8.ActualM23GeneralDerivative
public import Gap.Recovery.Section8.ActualM20ScalarAnnulusIntegrated
public import Gap.Recovery.Section8.ActualM23TransportMarkerVector
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 3000000 in
theorem actual_M23_general_truncated_split (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
    (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
    (hT:T≤1){h:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(N:ℕ):
    let β:=shortDyadicFraction h N
    let H:=roundH2Gradient (∫t,M23GeneralTruncatedGraph B J h β t∂logTime T)
    let Y:=M23GeneralDerivative A dg
    let b:=stdOrthonormalBasis ℝ (RoundBivector n)
    let V(r:ℝ):=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
    let E(x:Amb n):=∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n (weighted ρ) A (J.g t) l x)∂logTime T
    ∀ᵐx∂round n,⟪H x,x⟫_ℝ=0∧s⁻¹ • sphereBivector n x (H x)=V h x-V β x+s⁻¹ • E x:=by
  intro β H Y b V E
  let τ:=weighted ρ
  let μ:=logTime T
  have hβ:β∈Ioc 0 h:=⟨shortDyadicFraction_pos hh.1 N,shortDyadicFraction_le hh.1 N⟩
  obtain ⟨hGI,hH⟩:=actual_M23_general_truncated_gradient_integral B J hh hβ hT
  let G t x:=gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.g t z) y) x
  have hYm:Measurable (Function.uncurry Y):=M23GeneralDerivative_measurable pair hdg
  have hSum:=M20Component.cost_sum (T:=T) Q B.hs b hYm
  have hF(j:Fin (Module.finrank ℝ (RoundBivector n))):sourceCost Q T (M20Component b Y j)≠⊤:=by
    have hb:sourceCost Q T (M20Component b Y j)≤sourceCost Q T Y:=by
      rw [←hSum]
      exact Finset.single_le_sum (f:=fun j=>sourceCost Q T (M20Component b Y j)) (fun _ _=>bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top hFin hb
  have hPr:∀ᵐx∂round n,∀j:Fin (Module.finrank ℝ (RoundBivector n)),
      Integrable (fun t=>∫l in β*t..h*t,∫z,kernel n l x z•M20Component b Y j t z∂τ) μ∧
      s⁻¹*(∫t,(∫l in β*t..h*t,∫z,kernel n l x z•M20Component b Y j t z∂τ)∂μ)=
        Transport.projected s h T ρ (M20Component b Y j) x-Transport.projected s β T ρ (M20Component b Y j) x:=by
    apply ae_all_iff.2
    intro j
    exact actual_M20_scalar_annulus_integrated B hT hh hβ hU (M20Component.measurable b hYm j)
      (M20Component.central Q b hBand j) (hF j)
  have hβq(q:ℕ):shortDyadicFraction h q∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 q,(shortDyadicFraction_le hh.1 q).trans hh.2⟩
  choose u hu hue hui using fun q:ℕ=>actual_M23_general_annulus_fields B J (hβq q)
  have hUI(q:ℕ)(x:Amb n)(hx:‖x‖=Real.sqrt n):Integrable (fun t=>∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (J.g t) l x) μ:=by
    apply ((hui q x hx).1).congr
    filter_upwards [Comparison.ae_time T] with t ht
    exact hue q t ht.1 x
  filter_upwards [hGI,hH,hPr,round_support n] with x hGIx hHx hPrx hx
  have hTan:⟪H x,x⟫_ℝ=0:=by
    rw [hHx]
    have he:⟪∫t,G t x∂μ,x⟫_ℝ=∫t,⟪G t x,x⟫_ℝ∂μ:=by
      rw [real_inner_comm x (∫t,G t x∂μ),show (∫t,⟪G t x,x⟫_ℝ∂μ)=(∫t,⟪x,G t x⟫_ℝ∂μ) from integral_congr_ae (ae_of_all _ fun t=>real_inner_comm _ _)]
      exact ((innerSL ℝ x).integral_comp_comm hGIx).symm
    rw [he]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun t=>proj_tangent hn hx _
  refine ⟨hTan,?_⟩
  let S t:=∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (J.g t) l x
  have hSI:Integrable S μ:=integrable_finsetSum _ (fun q _=>hUI q x hx)
  have hES:(∫t,S t∂μ)=E x:=integral_finsetSum _ (fun q _=>hUI q x hx)
  have hCoord(r:ℝ)(j:Fin (Module.finrank ℝ (RoundBivector n))):⟪b j,V r x⟫_ℝ=Transport.projected s r T ρ (M20Component b Y j) x:=by
    unfold V M23ComponentsValue
    rw [inner_sum]
    simp only [real_inner_smul_right,OrthonormalBasis.inner_eq_ite]
    simp
  have hEq(j:Fin (Module.finrank ℝ (RoundBivector n))):
      ⟪b j,s⁻¹ • sphereBivector n x (H x)⟫_ℝ=⟪b j,V h x-V β x+s⁻¹ • E x⟫_ℝ:=by
    let L:=innerSL ℝ (b j)
    let aInt t:=∫l in β*t..h*t,∫z,kernel n l x z•M20Component b Y j t z∂τ
    have hA:Integrable aInt μ:=(hPrx j).1
    have hS':Integrable (fun t=>L (S t)) μ:=L.integrable_comp hSI
    have hP:∀ᵐt∂μ,L (sphereBivectorCLM n x (G t x))=aInt t+L (S t):=by
      filter_upwards [Comparison.ae_time T] with t ht
      have hs:=phase_weak_dyadic_killing_split hn pair p (hWeak t ht) hh.1 ht.1 N x
      let P:=∫v in β*t..h*t,fixedSpaceHeat n v (killingCurrent (weakChargeCurrent ρ A (dg t))) x
      change sphereBivectorCLM n x (G t x)=P+S t at hs
      rw [hs,map_add]
      have he:=M23_general_derivative_annulus_coordinate hn p pair (hWeak t ht) (mul_pos hβ.1 ht.1) (mul_le_mul_of_nonneg_right hβ.2 ht.1.le) x (b j)
      exact congrArg (· + L (S t)) he
    change L (s⁻¹ • sphereBivectorCLM n x (H x))=L (V h x-V β x+s⁻¹ • E x)
    rw [map_smul,hHx,map_add,map_sub,map_smul]
    have hc1:L (V h x)=Transport.projected s h T ρ (M20Component b Y j) x:=hCoord h j
    have hc2:L (V β x)=Transport.projected s β T ρ (M20Component b Y j) x:=hCoord β j
    rw [hc1,hc2]
    simp only [smul_eq_mul]
    rw [←(sphereBivectorCLM n x).integral_comp_comm hGIx,←L.integral_comp_comm ((sphereBivectorCLM n x).integrable_comp hGIx),integral_congr_ae hP,integral_add hA hS',L.integral_comp_comm hSI,hES,mul_add]
    exact congrArg (· + s⁻¹*L (E x)) (hPrx j).2
  rw [←b.sum_repr' (s⁻¹ • sphereBivector n x (H x)),←b.sum_repr' (V h x-V β x+s⁻¹ • E x)]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact hEq j
end YauGap.Recovery
