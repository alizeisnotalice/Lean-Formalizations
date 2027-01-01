module

public import Gap.Angular.ActualPrimitiveCaccioppoli
public import Gap.Angular.ActualSingleSourceTraces
public import Gap.Angular.ActualCommonCentralMultiplier
public import Gap.Angular.RankThreeMultiplierLength

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The derivative of the true normalized single primitive is a volume
multiplier on any fixed central enlargement with the actual scalar trace. -/
theorem actual_single_primitive_central_multiplier
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
    {t c C : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let D x := s⁻¹ • scalePrimitiveGradient v t x
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    (∀ x ∉ centralBand c C s v t, η x = 0) →
    (∫ x,η x^2*‖D x‖^2 ∂round n) ≤ (8*C^2*K+408*C^2)*scalarFirstEnergy t η := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let D x := s⁻¹ • scalePrimitiveGradient v t x
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  let E := scalarFirstEnergy t η
  change (∀ x ∉ centralBand c C s v t, η x = 0) →
    (∫ x,η x^2*‖D x‖^2 ∂round n) ≤ (8*C^2*K+408*C^2)*E
  intro hηS
  have hC : 0 ≤ C := hc.le.trans hcC
  have hCen := common_central_ceiling hs ht hC hsmall
  have hηC (x : Amb n) (hx : C*s < v t x) : η x = 0 := hηS x fun hMem ↦ hx.not_ge hMem.2
  have hEst := actual_primitive_central_caccioppoli hn p h hs hε hb hM u q hq hq₀ hu ht htU hC hCen hη hηC
  obtain ⟨_,hTr,_⟩ := actual_single_central_source_traces hn p h hs hε hb hM u q hq hq₀ hu ht ht₁ htU hc hcC hsmall
  have hTrace := hTr hη hηS
  change _ ≤ (8*C/s)*(∫ x,obstacleWeight b (weightedH2Value p u) x*η x^2 ∂weighted ρ)+408*C^2*E at hEst
  refine hEst.trans ((add_le_add (mul_le_mul_of_nonneg_left hTrace (by positivity : 0 ≤ 8*C/s))
    (le_refl (408*C^2*E))).trans_eq ?_)
  dsimp only [K,E]
  field_simp [hs.ne']

end YauGap.Geometry
