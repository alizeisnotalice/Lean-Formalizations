module
public import Gap.Recovery.ActualPhaseBorelAngularDomination
public import Gap.Recovery.ActualSingleTimeAngularWeak
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 2000000

/-- Actual M38 absolute derivative pairing at one positive time,
with the signed self-angle paid by the same positive V angular form. -/
theorem phase_singleTime_self_pair {n:ℕ}(hn:2≤n)
    {ρ V G:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {dG:Amb n→Amb n}(hG:VolumeHOne G dG)(hGm:Measurable G)(hVm:Measurable V)
    {l s q E H:ℝ}(hl:0<l)(hl₁:l≤1)(hs:0<s)(hq:0≤q)(hE:0≤E)(hH:0≤H)
    (hVB:∀x,‖x‖=Real.sqrt n→V x∈Icc (0:ℝ) 2)
    (hGB:∀x,‖x‖=Real.sqrt n→|G x|≤9*V x)
    (hVJ:∀ᵐx∂round n,Endpoint.roundHeatPrimitive n l (ρ*V) x≤s*q)
    (hDiv:∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→
      (∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent ρ A dG) Y)^2≤E*roundFieldCost n l Y)
    (hCurl:∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl (by omega:0<n) pair (hG.1.toLp G) (hG.2.1.toLp dG)) Y)^2≤
        H*(∫x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n)):
    let hρG:=physicalDensity_memLp pair.1.continuous hG.1
    let U:=(s⁻¹:ℝ) • roundPrimitiveGraphMap (by omega:0<n) hl.le (hρG.toLp (ρ*G))
    2*|∫x,⟪A x (dG x),roundH2Gradient U x⟫_ℝ ∂weighted ρ|≤
      s⁻¹*(normalDefect ρ A G+24*E+12*H)+
      (1+180/(1-Real.exp (-1)))*81*q*(∫x,V x ∂weighted ρ)+
      81*s⁻¹*RoundNormal.angularI n (by omega:0<n) ρ A l (V∘radial n) (V∘radial n):=by
  intro hρG U
  have hn₀:0<n:=by omega
  have hV:MemLp V 2 (round n):=MemLp.of_bound hVm.aestronglyMeasurable 2
    ((round_support n).mono fun x hx=>by rw [Real.norm_of_nonneg (hVB x hx).1];exact (hVB x hx).2)
  have hA:=actual_singleTimeAngular_weak_real hn pair hV hG hGm hs (by norm_num:0≤(9:ℝ))
    hl hl₁ hq hE hH (by norm_num:0≤(2:ℝ)) hVB hGB hVJ hDiv hCurl
  have hI': |RoundNormal.angularI n hn₀ ρ A l (G∘radial n) (G∘radial n)|≤
      81*RoundNormal.angularI n hn₀ ρ A l (V∘radial n) (V∘radial n):=by
    simpa only [show (9:ℝ)^2=81 by norm_num] using
      phase_angular_abs_le_positive hn₀ pair hVm hl (by norm_num:0≤(9:ℝ)) (by norm_num:0≤(2:ℝ)) hVB hGB
  let a:=s⁻¹*RoundNormal.angularI n hn₀ ρ A l (G∘radial n) (G∘radial n)
  let b:=∫x,⟪A x (dG x),roundH2Gradient U x⟫_ℝ∂weighted ρ
  have hI₂:|a|≤81*s⁻¹*RoundNormal.angularI n hn₀ ρ A l (V∘radial n) (V∘radial n):=by
    unfold a
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left hI' (inv_nonneg.mpr hs.le)).trans_eq (by ring)
  have hb:2*|b|≤|a+2*b|+|a|:=by
    have h0:=abs_sub_le (a+2*b) 0 a
    rw [show a+2*b-a=2*b by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at h0
    simpa only [sub_zero,zero_sub,abs_neg] using h0
  refine hb.trans (add_le_add ?_ hI₂)
  change |a+2*b|≤_
  exact hA.trans_eq (by ring)
end YauGap.Recovery
