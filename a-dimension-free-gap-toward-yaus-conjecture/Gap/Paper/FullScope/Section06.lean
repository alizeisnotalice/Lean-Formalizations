module
public import Gap.Paper.Angle
public import Gap.Paper.ScoreDifferentiable
public import Gap.Paper.AngularEnergy
public import Gap.Angular.ComplexAngularIdentity
public import Gap.Geometry.TensorEnergyLemma64

@[expose] public noncomputable section

namespace YauGap.Paper
section
open MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.RoundNormal
variable {n : ℕ} {ρ F G : Amb n → ℝ} {A : Amb n → End n}

/- Original numbered environment 6.1: rotation_bivector_angle_comparison; actual original source declaration YauGap.Paper.lemma_6_1. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_6_1_rotation_bivector_angle_comparison (hn : 2 ≤ n) {t r κ : ℝ}
    (ht : 0 < t) (htr : t ≤ r^2) (hκ : 0 ≤ κ) (h : SmoothPair ρ A)
    (hK : ∀ u, 0 < u → u ≤ r^2 → ∀ y, ‖y‖ = Real.sqrt n →
      heatApply (kernel n) u ρ y ≤ κ / Real.sqrt u)
    (hmF : Measurable F) (hmG : Measurable G)
    (hF0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ F x) (hG0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ G x)
    (hFR : MemLp F 2 (weighted ρ)) (hGR : MemLp G 2 (weighted ρ)) :
    angularIHat n (by omega) ρ A t (F ∘ radial n) (G ∘ radial n) ≤
      2 * angularI n (by omega) ρ A t (F ∘ radial n) (G ∘ radial n) +
      2880 * κ * Real.sqrt t * Real.sqrt (∫ x, F x ^ 2 ∂weighted ρ) *
        Real.sqrt (∫ x, G x ^ 2 ∂weighted ρ) := by
  first
  | exact YauGap.Paper.lemma_6_1
  | apply YauGap.Paper.lemma_6_1 <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory
open scoped ContDiff TensorProduct
open YauGap.Heat

/- Original numbered environment 6.2: differentiable_distributional_score; actual original source declaration YauGap.Paper.lemma_6_2_differentiable_distributional. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_6_2_differentiable_distributional_score {n : ℕ} (hn : 2 ≤ n) {ρ F : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {v : ℝ} (hv : 0 < v) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hF : Differentiable ℝ F) :
    sphereBivector n x (gradS (stressedHeat n (weighted ρ) F v) x) =
      weakTangentHeat n (weighted ρ) A F v x + normalScoreVector n (weighted ρ) A F v x ∧
    ∀ e : Amb n ⊗[ℝ] Amb n, ‖e‖ = 1 →
      ‖lineComplement e (normalScoreVector n (weighted ρ) A F v x)‖ ^ 2 ≤
        angularError n (weighted ρ) A F e v x *
          (deriv (Heat.heatMass n (weighted ρ) x) v + Heat.heatMass n (weighted ρ) x v / (2*v)) := by
  first
  | exact YauGap.Paper.lemma_6_2_differentiable_distributional
  | apply YauGap.Paper.lemma_6_2_differentiable_distributional <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
open YauGap.Geometry YauGap.Selection YauGap.Endpoint

/- Original numbered environment 6.3: angular_energy; actual original source declaration YauGap.Paper.lemma_6_3. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_6_3_angular_energy : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ hn : 2 ≤ n,
    ∀ (ρ : Amb n → ℝ) (A : Amb n → End n), SmoothPair ρ A →
    ∀ G : Amb n → ℝ, ContDiff ℝ ∞ G → ∃ u, AngularIdentity (by omega : 0 < n) ρ A G u C := by
  first
  | exact YauGap.Paper.lemma_6_3
  | apply YauGap.Paper.lemma_6_3 <;> assumption
end
end YauGap.Paper

namespace YauGap.Geometry
section
open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace
open YauGap.Endpoint YauGap.Selection
variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/- Original numbered environment 6.3: complex_component_angular_energy; actual original source declaration YauGap.Geometry.lemma63_angular_energy_complex. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_6_3_complex_component_angular_energy (hn : 0 < n) (h : SmoothPair ρ A)
    (G : Amb n → ℂ) (hRe : ContDiff ℝ ∞ (fun x ↦ (G x).re))
    (hIm : ContDiff ℝ ∞ (fun x ↦ (G x).im)) :
    let g₁ := fun x ↦ (G x).re
    let g₂ := fun x ↦ (G x).im
    ∃ u₁ u₂ : Amb n → ℝ, ContDiff ℝ ∞ u₁ ∧ ContDiff ℝ ∞ u₂ ∧
      (∫ x, u₁ x ∂round n) = 0 ∧ (∫ x, u₂ x ∂round n) = 0 ∧
      (∀ x, ‖x‖ = Real.sqrt n → -lapS u₁ x = ρ x*g₁ x - (∫ y,g₁ y ∂weighted ρ)) ∧
      (∀ x, ‖x‖ = Real.sqrt n → -lapS u₂ x = ρ x*g₂ x - (∫ y,g₂ y ∂weighted ρ)) ∧
      ∀ t : ℝ, 0 < t →
        let p := Real.toNNReal t
        let μ₁ := ∫ y,g₁ y ∂weighted ρ
        let μ₂ := ∫ y,g₂ y ∂weighted ρ
        let J₁ x := u₁ x - scalarRotationHeat hn p u₁ x + t*μ₁
        let J₂ x := u₂ x - scalarRotationHeat hn p u₂ x + t*μ₂
        (∀ x, ‖x‖ = Real.sqrt n → J₁ x = roundHeatPrimitive n t (fun y ↦ ρ y*g₁ y) x ∧
          J₂ x = roundHeatPrimitive n t (fun y ↦ ρ y*g₂ y) x) ∧
        chargeAngularAt hn p ρ A g₁ + chargeAngularAt hn p ρ A g₂ =
          normalDefect ρ A g₁ + normalDefect ρ A g₂ +
            (chargeCorrectedPair hn 0 ρ A g₁ u₁ - chargeCorrectedPair hn p ρ A g₁ u₁) +
            (chargeCorrectedPair hn 0 ρ A g₂ u₂ - chargeCorrectedPair hn p ρ A g₂ u₂) -
            2 * (mixedEnergy (weighted ρ) A g₁ J₁ + mixedEnergy (weighted ρ) A g₂ J₂) +
            (∫ x, g₁ x * roundHeatPrimitive n t (fun y ↦ ρ y*g₁ y) x ∂weighted ρ) +
            (∫ x, g₂ x * roundHeatPrimitive n t (fun y ↦ ρ y*g₂ y) x ∂weighted ρ) -
            t * (μ₁^2 + μ₂^2) := by
  first
  | exact YauGap.Geometry.lemma63_angular_energy_complex
  | apply YauGap.Geometry.lemma63_angular_energy_complex <;> assumption
end
end YauGap.Geometry

namespace YauGap.Paper
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval
open Geometry Recovery
variable {n : ℕ}

/- Original numbered environment 6.4: tensor_energy_dual; actual original source declaration YauGap.Paper.lemma_6_4. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_6_4_tensor_energy_dual
    (hn : 0 < n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {t : ℝ} (ht : 0 < t) :
    let Q := fun r : ℝ => tensorRotationHeat hn (Real.toNNReal r) V
    (roundTensorPair n V V - roundTensorPair n V (Q t) ≤
      4 * ∫ r in 0..t/2, (∫ x, roundTensorHalfCurlSq (Q r) x ∂round n) +
        (∫ x, ‖divTensor (Q r) x‖^2 ∂round n)) ∧
    (∃ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y ∧ TangentRankThree Y ∧
      (∫ x, ‖Y x‖^2 ∂round n) ≤ t/2 ∧ (∫ x, rankThreeGradientSq Y x ∂round n) ≤ 1/2 ∧
      roundRankThreePair n (roundCurlRankThree V) Y =
        Real.sqrt (∫ r in 0..t/2, ∫ x, 2*roundTensorHalfCurlSq (Q r) x ∂round n)) ∧
    (∀ C ≥ (0 : ℝ), (∀ Z : Amb n → Amb n, ContDiff ℝ ∞ Z →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Z x,x⟫_ℝ = 0) →
      (roundVectorPair n (divTensor V) Z)^2 ≤ C*
        (∫ x, (t/2)⁻¹*‖Z x‖^2+hsSq (covD Z x) ∂round n)) →
      (∫ r in 0..t/2, ∫ x, ‖divTensor (Q r) x‖^2 ∂round n) ≤ (3/2)*C) := by
  first
  | exact YauGap.Paper.lemma_6_4
  | apply YauGap.Paper.lemma_6_4 <;> assumption
end
end YauGap.Paper

