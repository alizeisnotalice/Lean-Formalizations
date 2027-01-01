module
public import Gap.Recovery.Section8.ActualM23TransportMarkerUniform
public import Gap.Recovery.Section8.ActualM20VectorVolumeDual
public import Gap.Recovery.Section8.ActualM20VectorTraceSmall
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace Transport Comparison Transfer Components
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000 in
theorem actual_M23_transport_marker_small {c C M B₀ δ:ℝ}(hc:0<c)(hcc:c≤C)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ):
    ∃ D>0,∀{n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (Q:CommonPhysicalSources hn p pair s ι)(B:Transport.Range Q c C T)(hT:T≤1){r L:ℝ}(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
      (hL:0≤L)(B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)
      {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
      {κ:Type*}[Fintype κ](b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
      (N:κ→ℝ→ℝ)(hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
      (hDual:∀j,∀ᵐ t∂logTime T,0≤N j t∧DualBound t (ρ*M20Component b Y j t) (N j t))
      (G:Lp ℝ 2 (weighted ρ))(hG:∀ᵐx∂weighted ρ,|G x|≤B₀)(hGW:∀ᵐx∂weighted ρ,(G x)^2≤M*Q.weight x),
      let U:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm G
      let V:=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
      let d:=∑j,∫t,(N j t)^2∂logTime T
      (∫⁻x,ENNReal.ofReal ((roundH2Value U x)^2*‖V x‖^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖roundH2Gradient U x‖^2*‖V x‖^2)∂round n)≤
      ENNReal.ofReal M*(2*(ENNReal.ofReal (M20NearConstant c C r L/s)*ENNReal.ofReal d+
        ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*gainExponent))*sourceCost Q T Y))+
        ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (D*(d/s)):=by
  obtain ⟨D,hD,hVol⟩:=actual_M20_vector_volume_dual hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair ι Q B hT r L hr hU hL B' E _ _ _ _ _ κ _ b Y hY hBand hFin N hN hDual G hG hGW U V d
  classical
  let v j:=Transport.projected s r T ρ (M20Component b Y j)
  obtain ⟨dv,hdv,hEner⟩:=hVol hn Q B hT hr hU b hY hBand hFin N hN hDual
  have ht:=actual_M20_vector_trace_small B hr hL B' b hY hBand hFin N hN hDual
  have hGrad:s^2*(∑j,∫x,‖dv j x‖^2∂round n)≤D*d:=by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>?_ ) (sq_nonneg s)) hEner
    have h₁:Integrable (fun x=>(v j x)^2) (round n):=(hdv j).1.integrable_sq
    have h₂:Integrable (fun x=>‖dv j x‖^2) (round n):=(hdv j).2.1.integrable_norm_pow (p:=2) (by norm_num)
    rw [integral_add h₁ h₂]
    exact le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)
  have hGrad':ENNReal.ofReal (s*(∑j,∫x,‖dv j x‖^2∂round n))≤ENNReal.ofReal (D*(d/s)):=by
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_div_assoc]
    apply (le_div_iff₀ B.hs).mpr
    convert hGrad using 1 <;> ring
  exact actual_M23_transport_marker_components (Q:=Q) B.hs hδ hM hB₀ G hG hGW b v dv hdv ht hGrad'
end YauGap.Recovery
