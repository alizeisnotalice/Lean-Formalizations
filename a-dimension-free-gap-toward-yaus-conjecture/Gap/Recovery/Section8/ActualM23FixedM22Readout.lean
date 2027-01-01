module
public import Gap.Recovery.Section8.ActualM23GeneralAccumulatedTraceFinite
public import Gap.Recovery.Section8.ActualM23GeneralAccumulatedWedgeFinite
public import Gap.Core.Comparison.CommonWedge
public import Gap.Core.Comparison.CommonAngle
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T D:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 2200000 in
theorem actual_M23_fixed_angle_readout (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {W F:Amb n→ℝ}(hW:Charge W)(hF:Charge F){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
    (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t){r:ℝ}(hr:r∈Ioc 0 1):
    (∫⁻t,ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) F J.v r t)∂logTime T)=
      mixedTime T r (RoundNormal.angularIHat n hn ρ A) F W profile:=by
  unfold mixedTime
  apply lintegral_congr_ae
  filter_upwards [Comparison.ae_time T] with t ht
  congr 1
  unfold commonM21AngleKernel
  have hE:(∫x,F x*(∫y,kernel n (r*t) x y*J.v t y*roundNormalTraceAngle n A x y∂weighted ρ)∂weighted ρ)=
      ∫x,F x*(∫y,kernel n (r*t) x y*(W*profile t) y*roundNormalTraceAngle n A x y∂weighted ρ)∂weighted ρ:=by
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    apply congrArg (F x * ·)
    apply integral_congr_ae
    filter_upwards [hV t ht] with y hy
    rw [hy]
  rw [hE]
  obtain ⟨K,hK⟩:=hF.bdd
  have hG:=hW.mul (m.mask _ ht).charge
  obtain ⟨L,hL⟩:=hG.bdd
  exact round_normal_trace_angle_kernel_eq_angularIHat_borel hn pair (mul_pos hr.1 ht.1) hF.meas hG.meas hK hL

set_option maxHeartbeats 2100000 in
theorem actual_M23_fixed_wedge_readout (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
    (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t){r:ℝ}(hr:r∈Ioc 0 1)
    {Y:Amb n→Amb n}(hY:Measurable Y)(hTan:∀ᵐx∂round n,⟪Y x,x⟫_ℝ=0):
    (∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (r*t) ρ A (J.v t) x (Y x))∂round n∂logTime T)≤
    2*spatial (round n) T (projectedMass hn (fun _=>Y) r ρ A W profile)+
      ENNReal.ofReal (errorProfile (restrictedCoeff D C) s r*residence c C)*(∫⁻x,ENNReal.ofReal (‖Y x‖^2)∂round n):=by
  have hEq:(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (r*t) ρ A (J.v t) x (Y x))∂round n∂logTime T)=
    spatial (round n) T (transverse (fun _=>Y) r ρ A W profile):=by
    unfold spatial transverse
    apply lintegral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    apply lintegral_congr
    intro x
    congr 1
    unfold wedgeDensity
    apply integral_congr_ae
    filter_upwards [hV t ht] with y hy
    rw [hy]
  rw [hEq]
  exact fixed_wedge Q m hr hW hLaw hY hTan
end YauGap.Recovery
