module
public import Gap.Recovery.Section8.ActualM23BeforeTruncatedSplit
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 2800000 in
theorem actual_M23_before_split_bounds (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
    (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
    {h:ℝ}(hh:h∈Ioc 0 1)(N:ℕ){Z:ℝ→Amb n→Amb n}(hTan:∀ᵐt∂logTime T,∀ᵐx∂round n,⟪Z t x,x⟫_ℝ=0):
    let β:=shortDyadicFraction h N
    let H t:=gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.g t z) y)
    let Y:=M23GeneralDerivative A dg
    let b:=stdOrthonormalBasis ℝ (RoundBivector n)
    let V(r t:ℝ):=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) (weighted ρ) (M20Component b Y j t) x)
    let E(t:ℝ)(x:Amb n):=∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n (weighted ρ) A (J.g t) l x
    ∀ᵐt∂logTime T,∀ᵐx∂round n,
      ⟪A x (H t x),H t x⟫_ℝ≤4*s^2*(‖V h t x‖^2+‖V β t x‖^2)+2*roundBivectorStressQuad n A x (E t x) ∧
      ‖bivector (Z t x) (H t x)‖^2≤4*s^2*(‖Z t x‖^2*‖V h t x‖^2+‖Z t x‖^2*‖V β t x‖^2)+2*‖bivector (sphereBivector n x (Z t x)) (E t x)‖^2:=by
  intro β H Y b V E
  have hSp:=actual_M23_before_truncated_split B J hdg hWeak hBand hFin hh N
  filter_upwards [hSp,hTan] with t ht hz
  filter_upwards [ht,hz,round_support n] with x hx hzx hSphere
  have hA:=M23_split_stress hn pair hSphere hx.1 hx.2
  have hW:=M23_split_wedge hn hSphere hx.1 hzx hx.2
  rw [norm_smul,norm_smul,Real.norm_of_nonneg B.hs.le] at hA hW
  constructor <;> nlinarith only [hA,hW]
end YauGap.Recovery
