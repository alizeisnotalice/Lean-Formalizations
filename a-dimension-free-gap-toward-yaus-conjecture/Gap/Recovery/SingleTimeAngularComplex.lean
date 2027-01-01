module

public import Gap.Recovery.SingleTimeAngular
public import Gap.Angular.ComplexAngularIdentity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

def chargeComponent (G : Amb n → ℂ) (im : Bool) : Amb n → ℝ :=
  fun x => if im then (G x).im else (G x).re

/-- The real Hermitian estimate in (M:38), expressed in its two physical
real components. Both components use the same heat and positive law. -/
theorem actual_singleTimeAngular_complex (hn : 2 ≤ n)
    {ρ V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (G : Amb n → ℂ)
    (hV : Continuous V) (hG : ∀ b, ContDiff ℝ ∞ (chargeComponent G b))
    (hVpos : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ V x)
    {s C l q : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1) (hq : 0 ≤ q)
    (E H : Bool → ℝ) (hE : ∀ b, 0 ≤ E b) (hH : ∀ b, 0 ≤ H b)
    (hDom : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ‖G x‖ ≤ C*V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hDiv : ∀ b, ∀ W : Amb n → Amb n, ContDiff ℝ ∞ W →
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0) →
      (roundVectorPair n (fun x => ρ x • A x (gradS (chargeComponent G b) x)) W)^2 ≤
        (E b)*(∫ x,l⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n))
    (hCurl : ∀ b, ∀ W : Amb n → RankThree n, ContDiff ℝ ∞ W → TangentRankThree W →
      (roundRankThreePair n (roundCurlRankThree (roundChargeTensor ρ A (chargeComponent G b))) W)^2 ≤
        (H b)*(∫ x,l⁻¹*‖W x‖^2+rankThreeGradientSq W x ∂round n)) :
    ∃ U₀ U₁ : Amb n → ℝ, ContDiff ℝ ∞ U₀ ∧ ContDiff ℝ ∞ U₁ ∧
      (∀ x, ‖x‖ = Real.sqrt n →
        U₀ x = s⁻¹*Endpoint.roundHeatPrimitive n l (fun y => ρ y*chargeComponent G false y) x ∧
        U₁ x = s⁻¹*Endpoint.roundHeatPrimitive n l (fun y => ρ y*chargeComponent G true y) x) ∧
      |s⁻¹*(chargeAngularAt (by omega : 0 < n) (Real.toNNReal l) ρ A (chargeComponent G false) +
        chargeAngularAt (by omega : 0 < n) (Real.toNNReal l) ρ A (chargeComponent G true)) +
        2*(mixedEnergy (weighted ρ) A (chargeComponent G false) U₀ +
          mixedEnergy (weighted ρ) A (chargeComponent G true) U₁)| ≤
        s⁻¹*(normalDefect ρ A (chargeComponent G false) + normalDefect ρ A (chargeComponent G true) +
          12*(E false+E true)+6*(H false+H true)) +
        2*(1+180/(1-Real.exp (-1)))*C^2*q*(∫ x,V x ∂weighted ρ) := by
  have hn₀ : 0 < n := by omega
  have hDom' (b : Bool) (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      |chargeComponent G b x| ≤ C*V x := by
    rcases b with _ | _
    · exact (Complex.abs_re_le_norm (G x)).trans (hDom x hx)
    · exact (Complex.abs_im_le_norm (G x)).trans (hDom x hx)
  obtain ⟨U₀,hU₀,hR₀,h₀⟩ := actual_singleTimeAngular_real hn h hV (hG false)
    hVpos hs hC hl hl₁ hq (hE false) (hH false) (hDom' false) hFirst (hDiv false) (hCurl false)
  obtain ⟨U₁,hU₁,hR₁,h₁⟩ := actual_singleTimeAngular_real hn h hV (hG true)
    hVpos hs hC hl hl₁ hq (hE true) (hH true) (hDom' true) hFirst (hDiv true) (hCurl true)
  refine ⟨U₀,U₁,hU₀,hU₁,fun x hx => ⟨hR₀ x hx,hR₁ x hx⟩,?_⟩
  let a (b : Bool) (U : Amb n → ℝ) := s⁻¹*chargeAngularAt hn₀ (Real.toNNReal l) ρ A (chargeComponent G b) +
    2*mixedEnergy (weighted ρ) A (chargeComponent G b) U
  have hEq : s⁻¹*(chargeAngularAt hn₀ (Real.toNNReal l) ρ A (chargeComponent G false) +
        chargeAngularAt hn₀ (Real.toNNReal l) ρ A (chargeComponent G true)) +
        2*(mixedEnergy (weighted ρ) A (chargeComponent G false) U₀ +
          mixedEnergy (weighted ρ) A (chargeComponent G true) U₁) = a false U₀ + a true U₁ := by
    unfold a
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq ?_)
  ring

end YauGap.Recovery
