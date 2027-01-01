module
public import Gap.Recovery.Section8.ActualM20WeakSliceDualTrace
public import Gap.Core.Rough.Moment
public import Gap.Core.Components.M16
public import Gap.Recovery.Section8.ActualM20ScalarAnnulusDifference
public import Gap.Recovery.Section8.ActualM20WeakPrimitiveValue
public import Gap.Core.Rough.Physical
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Rough
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 2600000 in
theorem actual_M20_before_scalar_volume_at (B:Transport.Range Q c C T){t r:ℝ}(ht:t∈Ioc 0 T)(hr:r∈Ioc 0 1)
    {Y g:Amb n→ℝ}(hRep:Y=ᵐ[weighted ρ]g)(hg:Components.Source Q c C t g)(hLp:MemLp (ρ*g) 2 (round n)):
    let V x:=s⁻¹*integrateHeat (r*t) (weighted ρ) Y x
    ∃ dV,VolumeHOne V dV ∧ s*(∫x,‖dV x‖^2∂round n)≤4*traceConstant C*r^(49/100:ℝ)*Components.cost Q g:=by
  intro V
  let f:=hLp.toLp (ρ*g)
  let U:=roundPrimitiveGraphMap hn (mul_pos hr.1 ht.1).le f
  let N:=Real.sqrt (traceConstant C*s*r^(49/100:ℝ)*Components.cost Q g)
  have hN₀:0≤traceConstant C*s*r^(49/100:ℝ)*Components.cost Q g:=
    mul_nonneg (mul_nonneg (mul_nonneg (traceConstant_nonneg (B.hc.le.trans B.hcc)) B.hs.le) (Real.rpow_nonneg hr.1.le _)) (cost_nonneg Q B.hs.le g)
  have hD:DualBound (r*t) f N:=by
    intro z hz
    have he:(∫x,f x*z x∂round n)=∫x,(ρ*g) x*z x∂round n:=integral_congr_ae (hLp.coeFn_toLp.mono fun x hx=>by change f x*z x=(ρ*g) x*z x; exact congrArg (·*z x) hx)
    rw [he]
    exact Components.M16 B ht hr hg z hz
  obtain ⟨U₀,hU₀,hL,hBudget⟩:=weak_scalar_round_primitive_energy hn (mul_pos hr.1 ht.1) f hD
  have hEq:U=U₀:=roundH2Value_injective hn ((roundPrimitiveGraphMap_spec hn (mul_pos hr.1 ht.1).le f).1.trans hU₀.symm)
  have hVal:roundH2Value U=ᵐ[round n]fun x=>integrateHeat (r*t) (weighted ρ) Y x:=by
    apply (actual_M20_weak_primitive_value hn (mul_pos hr.1 ht.1) hLp).trans
    apply ae_of_all
    intro x
    change integrateHeat (r*t) (round n) (ρ*g) x=integrateHeat (r*t) (weighted ρ) Y x
    rw [heat_congr hRep]
    have he:=Rough.physical_at pair (fun _=>g) r (Real.log t) x
    rw [Real.exp_log ht.1] at he
    change integrateHeat (r*t) (round n) (ρ*g) x=integrateHeat (r*t) (weighted ρ) g x at he
    exact he
  have hSob:=roundDomain_volumeHOne U
  have hRepV:V=ᵐ[round n]fun x=>s⁻¹*roundH2Value U x:=hVal.symm.mono fun x hx=>congrArg (s⁻¹*·) hx
  refine ⟨s⁻¹ • roundH2Gradient U,?_,?_⟩
  · exact volumeHOne_congr_ae (volumeHOne_smul s⁻¹ hSob) hRepV.symm (ae_eq_refl _)
  · have hG:‖roundH2Gradient U‖^2≤4*N^2:=by
      rw [hEq]
      exact le_trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (mul_pos hr.1 ht.1).le) (sq_nonneg _))) hBudget
    have hInt:=lp_norm_sq_eq_of_ae (roundH2Gradient U) (roundH2Gradient U) (ae_eq_refl _)
    change s*(∫x,‖s⁻¹ • roundH2Gradient U x‖^2∂round n)≤_
    simp_rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le),mul_pow]
    rw [integral_const_mul,←hInt]
    change ‖roundH2Gradient U‖^2≤4*(Real.sqrt (traceConstant C*s*r^(49/100:ℝ)*Components.cost Q g))^2 at hG
    rw [Real.sq_sqrt hN₀] at hG
    have he:s*((s⁻¹)^2*‖roundH2Gradient U‖^2)=s⁻¹*‖roundH2Gradient U‖^2:=by field_simp [B.hs.ne']
    rw [he]
    calc
      _≤s⁻¹*(4*(traceConstant C*s*r^(49/100:ℝ)*Components.cost Q g)):=mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr B.hs.le)
      _=_:=by field_simp [B.hs.ne']
end YauGap.Recovery
