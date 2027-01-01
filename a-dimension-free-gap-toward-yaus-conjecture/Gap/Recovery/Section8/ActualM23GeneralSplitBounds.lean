module
public import Gap.Recovery.Section8.ActualM23GeneralTruncatedSplit
public import Gap.Recovery.Section8.ActualM23SplitAlgebra
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 2600000 in
theorem actual_M23_general_split_bounds (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
    (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
    (hT:T≤1){h:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(N:ℕ)
    {Z:Amb n→Amb n}(hTan:∀ᵐx∂round n,⟪Z x,x⟫_ℝ=0):
    let β:=shortDyadicFraction h N
    let H:=roundH2Gradient (∫t,M23GeneralTruncatedGraph B J h β t∂logTime T)
    let Y:=M23GeneralDerivative A dg
    let b:=stdOrthonormalBasis ℝ (RoundBivector n)
    let V(r:ℝ):=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
    let E(x:Amb n):=∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n (weighted ρ) A (J.g t) l x)∂logTime T
    ∀ᵐx∂round n,
      ⟪A x (H x),H x⟫_ℝ≤4*s^2*(‖V h x‖^2+‖V β x‖^2)+2*roundBivectorStressQuad n A x (E x) ∧
      ‖bivector (Z x) (H x)‖^2≤4*s^2*(‖Z x‖^2*‖V h x‖^2+‖Z x‖^2*‖V β x‖^2)+2*‖bivector (sphereBivector n x (Z x)) (E x)‖^2:=by
  intro β H Y b V E
  have hSp:=actual_M23_general_truncated_split B J hdg hWeak hBand hFin hT hh hU N
  filter_upwards [hSp,hTan,round_support n] with x hx hz hSphere
  have he:sphereBivector n x (H x)=s • V h x-s • V β x+E x:=by
    have hEq:=congrArg (fun y:RoundBivector n=>s • y) hx.2
    simpa only [smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul,smul_add,smul_sub] using hEq
  have hA:=M23_split_stress hn pair hSphere hx.1 he
  have hW:=M23_split_wedge hn hSphere hx.1 hz he
  rw [norm_smul,norm_smul,Real.norm_of_nonneg B.hs.le] at hA hW
  constructor <;> nlinarith only [hA,hW]
end YauGap.Recovery
