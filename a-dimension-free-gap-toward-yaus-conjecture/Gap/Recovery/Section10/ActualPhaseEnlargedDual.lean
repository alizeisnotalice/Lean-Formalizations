module
public import Gap.Recovery.Section10.ActualPhaseEnlargedCharge
public import Gap.Recovery.Section10.ActualPhaseShortCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
/-- The original V has the squared sum of the actual nonoscillatory and
residual charge costs; the residual can use the larger time t, while
the V estimates use the smaller time l. -/
theorem enlarged_actual_dual_row {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(h:SmoothPair ρ A)
    {u q V:Amb n→ℝ}{du dq dV:Amb n→Amb n}
    (hu:VolumeHOne u du)(hq:VolumeHOne q dq)(hv:VolumeHOne V dV)
    (he:u+q=ᵐ[round n]V)(hd:du+dq=ᵐ[round n]dV)
    {t l N₀ N₁ E₀ E₁ D₀ D₁:ℝ}(hl:0<l)(hlt:l≤t)(hE₁:0≤E₁)(hD₁:0≤D₁)
    (hN₀:normalDefect ρ A u≤N₀)(hN₁:normalDefect ρ A q≤N₁)
    (hE₀:∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent ρ A du) Y)^2≤E₀*roundFieldCost n l Y)
    (hE₁':∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent ρ A dq) Y)^2≤E₁*roundFieldCost n t Y)
    (hD₀:∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn h (hu.1.toLp u) (hu.2.1.toLp du)) Y)^2≤
        D₀*(∫x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n))
    (hD₁':∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn h (hq.1.toLp q) (hq.2.1.toLp dq)) Y)^2≤
        D₁*(∫x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n)):
    normalDefect ρ A V≤2*(N₀+N₁)∧
    (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent ρ A dV) Y)^2≤2*(E₀+E₁)*roundFieldCost n l Y)∧
    (∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn h (hv.1.toLp V) (hv.2.1.toLp dV)) Y)^2≤
        2*(D₀+D₁)*(∫x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n)):=by
  have hρ:∀ᵐx∂round n,|ρ x|≤p.upper:=(round_support n).mono fun x hx=>by
    rw [abs_of_nonneg (h.2.2.2 x hx).1.le]
    exact p.le_upper x hx
  have huρ:MemLp (ρ*u) 2 (round n):=memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable hu.1 hρ
  have hqρ:MemLp (ρ*q) 2 (round n):=memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable hq.1 hρ
  have hE₁s (Y:Amb n→Amb n)(hY:ContDiff ℝ ∞ Y)(hTan:∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0):
      (roundVectorPair n (weakChargeCurrent ρ A dq) Y)^2≤E₁*roundFieldCost n l Y:=
    (hE₁' Y hY hTan).trans (mul_le_mul_of_nonneg_left (roundFieldCost_shorter hn hl hlt hY) hE₁)
  have hD₁s (Y:Amb n→RankThree n)(hY:ContDiff ℝ ∞ Y)(hTan:TangentRankThree Y):
      (roundRankThreePair n (weakAnnulusNormalCurl hn h (hq.1.toLp q) (hq.2.1.toLp dq)) Y)^2≤
        D₁*(∫x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=
    (hD₁' Y hY hTan).trans (mul_le_mul_of_nonneg_left (rankThreeCost_shorter hn hl hlt hY) hD₁)
  obtain ⟨hN,hE,hSum,hCurl⟩:=weak_charge_sum_budgets hn p h hu hq huρ hqρ hE₀ hE₁s hD₀ hD₁s
  obtain ⟨hN_eq,hE_eq,hCurl_eq⟩:=weak_charge_congruence hn h hSum hv he hd
  refine ⟨?_,?_,?_⟩
  · rw [←hN_eq]
    exact hN.trans (mul_le_mul_of_nonneg_left (add_le_add hN₀ hN₁) (by norm_num))
  · intro Y hY hTan
    rw [←hE_eq Y]
    exact hE Y hY hTan
  · intro Y hY hTan
    rw [←hCurl_eq]
    exact hCurl Y hY hTan

end YauGap.Recovery
