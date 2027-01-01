module
public import Gap.Core.Half

/-! # Lemma 2.1. Corrected Hessian, the half bound and the three contractions -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Selection YauGap.Moving

/-- Each charge has a smooth ambient representative. Identities apply to
every such representative. The resolvent acts on the actual weighted graph,
so that its input includes every smooth ambient function. -/
theorem lemma_2_1 {n : ℕ} (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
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
  have hn' : 0 < n := by omega
  refine ⟨fun _ hf => exists_smooth_charge h s hf, ?_, ?_, ?_⟩
  · intro f g hf hg he
    exact ⟨fun x hx => correctedTensor_trace hn' h hx (he x hx),
      corrected_square hn' h hs hf hg he, normalDefect_nonneg hn' h g,
      fun x hx => corrected_divergence hn' h hf hg he hx⟩
  · exact fun f hf => sub_nonneg.mpr (stress_half_bound n hn _ A h.2.2.1 f hf)
  · let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    obtain ⟨p⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
    exact ⟨p, fun u => ⟨sub_nonneg.mpr (weighted_graph_half hn' h p u),
      weighted_graph_three_contractions hn' h p hs u⟩⟩

end YauGap.Paper
