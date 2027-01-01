module
public import Gap.Paper.Corrected
public import Gap.Paper.AbsoluteDensity
public import Gap.Paper.Trace
public import Gap.Geometry.TensorHeatLemma24

@[expose] public noncomputable section

namespace YauGap.Paper
section
open MeasureTheory
open scoped ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Selection YauGap.Moving

/- Original numbered environment 2.1: corrected_hessian; actual original source declaration YauGap.Paper.lemma_2_1. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_2_1_corrected_hessian {n : ℕ} (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) :
    (∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
      ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
        ∀ x, ‖x‖ = Real.sqrt n → ρ x * g x = -s * lapS f x) ∧
    (∀ f g : Amb n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ x, ‖x‖ = Real.sqrt n → ρ x * g x = -s * lapS f x) →
      (∀ x, ‖x‖ = Real.sqrt n →
        LinearMap.trace ℝ (Amb n) (correctedTensor ρ A s f g x).toLinearMap = 0) ∧
      ((∫ x, hsSq (correctedTensor ρ A s f g x) ∂round n) + normalDefect ρ A g =
        2*s*(mixedEnergy (weighted ρ) A f g - stressCovariance (weighted ρ) f g/2)) ∧
      0 ≤ normalDefect ρ A g ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        divTensor (correctedTensor ρ A s f g) x = s • gradS f x - ρ x • A x (gradS g x)) ∧
    (∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
      0 ≤ energy (weighted ρ) A f - variance (weighted ρ) f / 2) ∧
    (letI : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
     ∃ p : RoundDensityBounds ρ, ∀ u : RoundDomain n,
       let V := weightedH2Value p
       let L := weightedH2L p A h.2.1.continuous
       let C := weightedCenteredValue p
       let E := fun z => ⟪L z,V z⟫_ℝ
       let B := fun z => E z - ‖C z‖^2/2
       let v := (weightedGraphShift (by omega : 0 < n) p h.1.continuous hs).symm (V u)
       let w := u - v
       0 ≤ B u ∧
       (‖V v‖^2 ≤ ‖V u‖^2 ∧ ‖V w‖^2 ≤ ‖V u‖^2) ∧
       (E v ≤ E u ∧ E w ≤ E u) ∧ (B v ≤ B u ∧ B w ≤ B u)) := by
  first
  | exact YauGap.Paper.lemma_2_1
  | apply YauGap.Paper.lemma_2_1 <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Set
open scoped ContDiff
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Recovery
variable {n : ℕ}

/- Original numbered environment 2.2: absolute_heat_density; actual original source declaration YauGap.Paper.proposition_2_2. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_2_2_absolute_heat_density :
    ∀ n : ℕ, 2 ≤ n →
      IsRoundHeatKernel (kernel n) ∧ RoundHeatJointLaplacian (kernel n) ∧
      ∀ (τ : Measure (Amb n)) (A : Amb n → End n), IsStress τ A →
      ∀ x : Amb n, ‖x‖ = Real.sqrt n →
        (∀ t : ℝ, 0 < t → t ≤ 2 → |heatMass τ t x| ≤ 3 / Real.sqrt t) ∧
        MonotoneOn (fun t => Real.sqrt t * heatMass τ t x) (Ioi 0) ∧
        ∀ t v : ℝ, 0 < t → t ≤ v → heatMass τ t x ≤ Real.sqrt (v/t) * heatMass τ v x := by
  first
  | exact YauGap.Paper.proposition_2_2
  | apply YauGap.Paper.proposition_2_2 <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory
open scoped ContDiff
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Recovery

/- Original numbered environment 2.3: trace_inequality; actual original source declaration YauGap.Paper.corollary_2_3. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_2_3_trace_inequality :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (τ : Measure (Amb n)) (A : Amb n → End n),
      IsStress τ A → ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f → ∀ t : ℝ, 0 < t → t ≤ 1 →
        let L := ∫ x, f x ^ 2 ∂round n
        let G := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
        Real.sqrt (∫ x, (f x - heatApply (kernel n) t f x)^2 ∂τ) ≤
          C * t ^ (1/4 : ℝ) * Real.sqrt G ∧
        Real.sqrt (∫ x, f x ^ 2 ∂τ) ≤ C * Real.sqrt (L+G) ∧
        |(∫ y, heatMass τ t y * f y ^ 2 ∂round n) - (∫ y, f y ^ 2 ∂τ)| ≤
          C * t ^ (1/4 : ℝ) * (L+G) := by
  first
  | exact YauGap.Paper.corollary_2_3
  | apply YauGap.Paper.corollary_2_3 <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory
open scoped ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Selection YauGap.Recovery

/- Original numbered environment 2.4: tensor_heat_commutation_and_smoothing; actual original source declaration YauGap.Paper.lemma_2_4. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_2_4_tensor_heat_commutation_and_smoothing :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      let hn0 : 0 < n := by omega
      let Q := tensorRotationHeat hn0
      let P := scalarRotationHeat hn0
      let H := roundRoughHeat hn0
      (∀ (t : NNReal) (V : Amb n → End n), Continuous V →
        (∀ x, roundTensorTrace (Q t V) x = P t (roundTensorTrace V) x) ∧
        (StationaryRoundTensor V → StationaryRoundTensor (Q t V))) ∧
      (∀ (t : NNReal) (f : Amb n → ℝ), ContDiff ℝ ∞ f →
        (∀ x, gradS (P t f) x = vectorRotationHeat hn0 t (gradS f) x) ∧
        (∀ x, hessS (P t f) x = Q t (hessS f) x) ∧
        (∀ x, lapS (P t f) x = P t (lapS f) x)) ∧
      (∀ (t : NNReal) (V : Amb n → End n), ContDiff ℝ ∞ V →
        (∀ x, divTensor (Q t V) x = vectorRotationHeat hn0 t (divTensor V) x) ∧
        (∀ x u, covDTensor (Q t V) x u =
          ∫ g : TensorRotationGroup n,
            rotateTensor g (fun y => covDTensor V y ((g : End n) u)) x
            ∂tensorHeatLaw n hn0 t)) ∧
      (∀ (V : Amb n → End n), SmoothSymmetricRoundTensor V →
        TensorHeatDivergence hn0 V ∧
        (∀ (t : NNReal) (x : Amb n),
          Q t V x = restoreRotationTrace (t : ℝ) (H t V) (P t (roundTensorTrace V)) x) ∧
        TensorHeatSmoothing hn0 C V) ∧
      (∀ (f : Amb n → ℝ), ContDiff ℝ ∞ f → ScalarHeatSmoothing C f) := by
  first
  | exact YauGap.Paper.lemma_2_4
  | apply YauGap.Paper.lemma_2_4 <;> assumption
end
end YauGap.Paper

