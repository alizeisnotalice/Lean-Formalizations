module
public import Gap.Recovery.Section8.ActualM20VectorComponents
public import Gap.Recovery.Section8.ActualM20WeakScalarVolumeDual
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000 in
theorem actual_M20_vector_volume_dual {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D>0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      {ι:Type*}{s T r:ℝ}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(hT:T≤1)(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
      {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
      {κ:Type*}[Fintype κ](b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}
      (hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
      (N:κ→ℝ→ℝ)(hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
      (hDual:∀j,∀ᵐ t∂logTime T,0≤N j t∧DualBound t (ρ*M20Component b Y j t) (N j t)),
      let V j:=Transport.projected s r T ρ (M20Component b Y j)
      ∃ dV:κ→Amb n→Amb n,(∀j,VolumeHOne (V j) (dV j))∧
        s^2*(∑j,∫x,(V j x)^2+‖dV j x‖^2∂round n)≤D*(∑j,∫t,(N j t)^2∂logTime T):=by
  obtain ⟨D,hD,hVol⟩:=actual_M20_weak_scalar_volume_dual hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A p pair ι s T r Q B hT hr hU E _ _ _ _ _ κ _ b Y hY hBand hFin N hN hDual V
  classical
  have hSum:=M20Component.cost_sum (T:=T) Q B.hs b hY
  have hF(j:κ):sourceCost Q T (M20Component b Y j)≠⊤:=by
    have hb:sourceCost Q T (M20Component b Y j)≤sourceCost Q T Y:=by
      rw [←hSum]
      exact Finset.single_le_sum (f:=fun j=>sourceCost Q T (M20Component b Y j)) (fun _ _=>bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top hFin hb
  choose d hd hE using fun j=>hVol hn Q B hT hr hU (M20Component.measurable b hY j).aestronglyMeasurable
    (M20Component.central Q b hBand j) (hF j) (N j) (hN j) (hDual j)
  refine ⟨d,hd,?_⟩
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _=>hE j).trans_eq ?_
  rw [Finset.mul_sum]
end YauGap.Recovery
