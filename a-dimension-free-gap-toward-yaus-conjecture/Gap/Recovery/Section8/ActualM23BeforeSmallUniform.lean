module
public import Gap.Recovery.Section8.ActualM23BeforeVectorMarkerSmall
public import Gap.Recovery.Section8.M23BeforeSmallUniformAlgebra
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1800000 in
theorem actual_M23_before_small_uniform (B:Transport.Range Q c C T){r δ M B₀ L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)(hδ:0<δ)(hM:0≤M)(hB₀:0≤B₀)
    {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
    {κ:Type*}[Fintype κ](b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:κ→ℝ→ℝ)(hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))(hDual:∀j,∀ᵐt∂logTime T,0≤N j t∧DualBound t (ρ*M20Component b Y j t) (N j t))
    (G:ℝ→Lp ℝ 2 (weighted ρ))(hG:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,|G t x|≤B₀)
    (hGW:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,(G t x)^2≤M*Q.weight x)
    (F:ℝ→Amb n→ℝ)(Z:ℝ→Amb n→Amb n)(hF:Measurable (Function.uncurry F))(hZ:Measurable (Function.uncurry Z))
    (hRep:∀ᵐt∂logTime T,let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (G t)
      (roundH2Value u : Amb n→ℝ)=ᵐ[round n]F t ∧ (roundH2Gradient u : Amb n→Amb n)=ᵐ[round n]Z t):
    let V t:=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) (weighted ρ) (M20Component b Y j t) x)
    (∫⁻t,((∫⁻x,ENNReal.ofReal ((F t x)^2*‖V t x‖^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*
      (∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V t x‖^2)∂round n))∂logTime T)≤
    ENNReal.ofReal (M*(4*massConstant (C*Real.exp L)/(1-Real.exp (-1)))+16*δ*B₀^2)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))*sourceCost Q T Y:=by
  intro V
  have h:=actual_M23_before_vector_marker_small B hr hL B' hδ hM hB₀ b hY hBand hFin N hN hDual G hG hGW F Z hF hZ hRep
  exact h.trans (M23_before_small_uniform_algebra B.hs (B.hc.trans_le B.hcc) hM hδ (Finset.sum_nonneg fun j _=>integral_nonneg fun _=>sq_nonneg _) hr _)
end YauGap.Recovery
