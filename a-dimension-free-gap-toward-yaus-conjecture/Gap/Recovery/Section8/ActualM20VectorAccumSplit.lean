module
public import Gap.Recovery.Section8.ActualM20ScalarAccumSplit
public import Gap.Recovery.Section8.ActualM23TransportMarkerVector
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint Transport Comparison Heat Rough Components Moving Selection
open scoped ENNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 2200000 in
theorem actual_M20_vector_accum_split (B:Transport.Range Q c C T)(hT:T≤1){r:ℝ}(hr:r∈Ioc 0 1)(hWindow:2*(1+r)*T≤Q.U)
    {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
    {κ:Type*}[Fintype κ](b:OrthonormalBasis κ ℝ E){Y U V:ℝ→Amb n→E}
    (hY:Measurable (Function.uncurry Y))(hU:Measurable (Function.uncurry U))(hV:Measurable (Function.uncurry V))
    (hUb:centralSource Q c C T U)(hVb:centralSource Q c C T V)
    (hUf:sourceCost Q T U≠⊤)(hVf:sourceCost Q T V≠⊤)
    (hSplit:∀ᵐt∂logTime T,Y t=ᵐ[weighted ρ]U t+V t):
    let f (Y:ℝ→Amb n→E):=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
    f Y=ᵐ[round n]f U+f V:=by
  intro f
  classical
  have hUcost:=M20Component.cost_sum (T:=T) Q B.hs b hU
  have hVcost:=M20Component.cost_sum (T:=T) Q B.hs b hV
  have hFj {W:ℝ→Amb n→E}(hW:(∑j,sourceCost Q T (M20Component b W j))=sourceCost Q T W)
      (hFin:sourceCost Q T W≠⊤)(j:κ):sourceCost Q T (M20Component b W j)≠⊤:=
    ne_top_of_le_ne_top hFin (by rw [←hW];exact Finset.single_le_sum (f:=fun j=>sourceCost Q T (M20Component b W j)) (fun _ _=>bot_le) (Finset.mem_univ j))
  have hSj(j:κ):∀ᵐt∂logTime T,M20Component b Y j t=ᵐ[weighted ρ]M20Component b U j t+M20Component b V j t:=by
    filter_upwards [hSplit] with t ht
    filter_upwards [ht] with x hx
    unfold M20Component
    change ⟪b j,Y t x⟫_ℝ=⟪b j,U t x⟫_ℝ+⟪b j,V t x⟫_ℝ
    change Y t x=U t x+V t x at hx
    rw [hx,inner_add_right]
  have hS:=ae_all_iff.2 (fun j=>actual_M20_scalar_accum_split B hT hr hWindow
    (M20Component.measurable b hY j) (M20Component.measurable b hU j) (M20Component.measurable b hV j)
    (M20Component.central Q b hUb j) (M20Component.central Q b hVb j)
    (hFj hUcost hUf j) (hFj hVcost hVf j) (hSj j))
  filter_upwards [hS] with x hx
  unfold f M23ComponentsValue
  change (∑j,Transport.projected s r T ρ (M20Component b Y j) x • b j)=
    (∑j,Transport.projected s r T ρ (M20Component b U j) x • b j)+(∑j,Transport.projected s r T ρ (M20Component b V j) x • b j)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hx j,Pi.add_apply,add_smul]
end YauGap.Recovery
