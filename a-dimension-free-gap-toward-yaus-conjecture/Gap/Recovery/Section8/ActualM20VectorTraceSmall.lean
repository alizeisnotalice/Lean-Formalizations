module
public import Gap.Recovery.Section8.ActualM20ScalarTraceSmall
public import Gap.Recovery.Section8.ActualM20VectorComponents
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
 {κ:Type*}[Fintype κ]
set_option maxHeartbeats 1800000 in
theorem actual_M20_vector_trace_small (B:Transport.Range Q c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)
    (b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:κ→ℝ→ℝ)(hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
    (hDual:∀j,∀ᵐ t∂logTime T,0≤N j t∧DualBound t (ρ*M20Component b Y j t) (N j t)):
    let V j:=Transport.projected s r T ρ (M20Component b Y j)
    (∑j,∫⁻x,‖V j x‖ₑ^2∂Q.law)≤
      2*(ENNReal.ofReal (M20NearConstant c C r L/s)*ENNReal.ofReal (∑j,∫t,(N j t)^2∂logTime T)+
      ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*gainExponent))*sourceCost Q T Y):=by
  intro V
  classical
  have hSum:=M20Component.cost_sum (T:=T) Q B.hs b hY
  have hF(j:κ):sourceCost Q T (M20Component b Y j)≠⊤:=by
    have hb:sourceCost Q T (M20Component b Y j)≤sourceCost Q T Y:=by
      rw [←hSum]
      exact Finset.single_le_sum (f:=fun j=>sourceCost Q T (M20Component b Y j)) (fun _ _=>bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top hFin hb
  refine (Finset.sum_le_sum (fun j _=>actual_M20_scalar_trace_small B hr hL B' (M20Component.measurable b hY j)
    (M20Component.central Q b hBand j) (hF j) (N j) (hN j) (hDual j))).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun j _=>integral_nonneg fun _=>sq_nonneg _),hSum]
end YauGap.Recovery
