module
public import Gap.Recovery.ActualPhaseLocalizedResidualSupport
public import Gap.Recovery.ActualSingleTimeAngularWeak
public import Gap.Recovery.Section10.ActualPhaseShortCost
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

/-- Combining the leading actual oscillatory field with its true
localized regularization error preserves the physical normal defect,
current, and rank-three curl, at either shorter positive heat time. -/
theorem localizedH_charge_sum {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hψ:ContDiff ℝ ∞ ψ)
    (hφB:∀v,|φ v|≤1)(hψB:∀v,|ψ v|≤1)(hψ1:∀v∈Icc (1/2:ℝ) 3,ψ v=1)
    (hK:0<K){ℓ:ℝ}(hℓ:2*K≤ℓ)(i:ℕ)(hi:i∈P.indices){t b:ℝ}(ht:t∈Ioc 0 T)
    (hb:b∈Ioc 0 1){D₀ E₀ N₀ R₀:ℝ}(hD:0≤D₀)(hE:0≤E₀)(hN:0≤N₀)(hR:0≤R₀):
    let n:=(I k).dim
    let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
    let g:=phaseOscillating (P:=P) φ i t
    let dg:=S.phaseOscillatingD φ i t
    let q:=S.localizedResidual (ψ*φ) ℓ i t
    let dq:=S.localizedResidualD (ψ*φ) ℓ i t
    let H:=S.localizedH (ψ*φ) ℓ i t
    let dH:=S.localizedHD (ψ*φ) ℓ i t
    normalDefect (I k).ρ (I k).A g≤D₀→normalDefect (I k).ρ (I k).A q≤R₀→
    (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dg) Y)^2≤E₀*roundFieldCost n (b*t) Y)→
    (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dq) Y)^2≤R₀*roundFieldCost n t Y)→
    ∀(hg:VolumeHOne g dg)(hq:VolumeHOne q dq),
    (∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hg.1.toLp g) (hg.2.1.toLp dg)) Y)^2≤
        N₀*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n))→
    (∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hq.1.toLp q) (hq.2.1.toLp dq)) Y)^2≤
        R₀*(∫x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n))→
    normalDefect (I k).ρ (I k).A H≤2*(D₀+R₀) ∧
    (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dH) Y)^2≤2*(E₀+R₀)*roundFieldCost n (b*t) Y) ∧
    ∃ hh:VolumeHOne H dH,∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hh.1.toLp H) (hh.2.1.toLp dH)) Y)^2≤
        2*(N₀+R₀)*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=by
  intro n hn g dg q dq H dH hDg hDq hCg hCq hg hq hKg hKq
  have hℓ₀:0<ℓ:=by linarith only [hK,hℓ]
  have hbt:0<b*t:=mul_pos hb.1 ht.1
  have hbt₁:b*t≤t:=mul_le_of_le_one_left ht.1.le hb.2
  have hCq' (Y:Amb n→Amb n)(hY:ContDiff ℝ ∞ Y)(hTan:∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0):
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dq) Y)^2≤R₀*roundFieldCost n (b*t) Y:=
    (hCq Y hY hTan).trans (mul_le_mul_of_nonneg_left (roundFieldCost_shorter hn hbt hbt₁ hY) hR)
  have hKq' (Y:Amb n→RankThree n)(hY:ContDiff ℝ ∞ Y)(hTan:TangentRankThree Y):
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hq.1.toLp q) (hq.2.1.toLp dq)) Y)^2≤
        R₀*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=
    (hKq Y hY hTan).trans (mul_le_mul_of_nonneg_left (rankThreeCost_shorter hn hbt hbt₁ hY) hR)
  obtain ⟨hD',hC',hu,hK'⟩:=weak_charge_sum_budgets hn (p k) (I k).pair hg hq
    (physicalDensity_memLp (I k).pair.1.continuous hg.1) (physicalDensity_memLp (I k).pair.1.continuous hq.1)
    hCg hCq' hKg hKq'
  have hH:VolumeHOne H dH:=S.localizedH_jet (hψ.mul hφ) hℓ₀ i hi t
  obtain ⟨hEq,hDeq⟩:=S.localized_residual_difference hφ hψ hφB hψB hψ1 hK hℓ i hi ht
  have he:g+q=ᵐ[round n] H:=by
    filter_upwards [hEq] with x hx
    change g x+q x=H x
    change q x=H x-g x at hx
    rw [hx];ring
  have hd:dg+dq=ᵐ[round n] dH:=by
    filter_upwards [hDeq] with x hx
    change dg x+dq x=dH x
    change dq x=dH x-dg x at hx
    rw [hx];abel
  obtain ⟨hdEq,hcEq,hkEq⟩:=weak_charge_congruence hn (I k).pair hu hH he hd
  refine ⟨?_,?_,hH,?_⟩
  · rw [←hdEq]
    exact hD'.trans (mul_le_mul_of_nonneg_left (add_le_add hDg hDq) (by norm_num))
  · exact fun Y hY hTan=>by rw [←hcEq Y];exact hC' Y hY hTan
  · exact fun Y hY hTan=>by rw [←hkEq];exact hK' Y hY hTan

end ActualPhaseP18Data
end YauGap.Recovery
