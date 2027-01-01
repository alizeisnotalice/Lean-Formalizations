module

public import Gap.Recovery.ActualSingleTimeAngularWeak
public import Gap.Recovery.SingleTimeAngularComplex

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Transfer InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The complex (H^1) single-time estimate in its real Hermitian
components. The primitive in each component is the same scalar heat
primitive in the closed physical H² graph. -/
theorem actual_singleTimeAngular_weak_complex (hn : 2 ≤ n)
    {ρ V : Amb n → ℝ} {G : Amb n → ℂ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {dG : Bool → Amb n → Amb n} (hV : MemLp V 2 (round n))
    (hG : ∀ b, VolumeHOne (chargeComponent G b) (dG b)) (hGm : Measurable G)
    {s C l q M : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (E H : Bool → ℝ) (hE : ∀ b, 0 ≤ E b) (hH : ∀ b, 0 ≤ H b)
    (hVB : ∀ x, ‖x‖ = Real.sqrt n → V x ∈ Icc 0 M)
    (hGB : ∀ x, ‖x‖ = Real.sqrt n → ‖G x‖ ≤ C*V x)
    (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q)
    (hDiv : ∀ b, ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A (dG b)) Y)^2 ≤
        E b*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : ∀ b, ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n (weakAnnulusNormalCurl (by omega : 0 < n) h
          ((hG b).1.toLp (chargeComponent G b)) ((hG b).2.1.toLp (dG b))) Y)^2 ≤ H b*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    let hn₀ : 0 < n := by omega
    let hρG := fun b => physicalDensity_memLp h.1.continuous (hG b).1
    let U := fun b => s⁻¹ • roundPrimitiveGraphMap hn₀ hl.le ((hρG b).toLp (ρ*chargeComponent G b))
    let F := fun b => s⁻¹*RoundNormal.angularI n hn₀ ρ A l
      (chargeComponent G b ∘ radial n) (chargeComponent G b ∘ radial n) +
        2*(∫ x,⟪A x (dG b x),roundH2Gradient (U b) x⟫_ℝ ∂weighted ρ)
    |F false+F true| ≤ s⁻¹*(normalDefect ρ A (chargeComponent G false)+
      normalDefect ρ A (chargeComponent G true)+24*(E false+E true)+12*(H false+H true)) +
      2*(1+180/(1-Real.exp (-1)))*C^2*q*(∫ x,V x ∂weighted ρ) := by
  intro hn₀ hρG U F
  have hGm' (b : Bool) : Measurable (chargeComponent G b) := by
    cases b
    · exact Complex.continuous_re.measurable.comp hGm
    · exact Complex.continuous_im.measurable.comp hGm
  have hGB' (b : Bool) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |chargeComponent G b x| ≤ C*V x := by
    cases b
    · exact (Complex.abs_re_le_norm _).trans (hGB x hx)
    · exact (Complex.abs_im_le_norm _).trans (hGB x hx)
  have hReal (b : Bool) : |F b| ≤ s⁻¹*(normalDefect ρ A (chargeComponent G b)+12*(2*E b)+6*(2*H b))+
      (1+180/(1-Real.exp (-1)))*C^2*q*(∫ x,V x ∂weighted ρ) :=
    actual_singleTimeAngular_weak_real hn h hV (hG b) (hGm' b) hs hC hl hl₁ hq (hE b) (hH b) hM
      hVB (hGB' b) hVJ (hDiv b) (hCurl b)
  exact (abs_add_le _ _).trans ((add_le_add (hReal false) (hReal true)).trans_eq (by ring))

end YauGap.Recovery
