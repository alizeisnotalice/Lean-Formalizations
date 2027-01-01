module
public import Gap.Core.Half
public import Gap.Selection.SmoothEndpointSelection

/-! # Lemma 4.1 and its application to arbitrary endpoint tests -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace YauGap.Paper
open YauGap.Selection

theorem lemma_4_1 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ → ℕ, ∀ input : EndpointSequence N, Nonempty (EndpointResponses input C) :=
  lemma41

theorem lemma_4_1_common (u : ℕ → Input) (h : Tendsto (fun i => (u i).cost) atTop (𝓝 (1/2))) :
    Nonempty (CommonTestResponses u 648) :=
  commonTestResponseSelection u h

/-- Every failure of the uniform result produces one actual family of four
smooth responses. No regularity theorem about selected eigenfunctions is
needed to obtain this implication. -/
theorem full_iff_no_selected :
    (∃ c : ℝ, 0 < c ∧ SmoothBound c ∧ CompletedBound c ∧
      ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)), Hypersurface M →
        ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (1 / 2 + c) * (n : ℝ) ≤ l) ↔
      ¬ ∃ u : ℕ → Input, Tendsto (fun i => (u i).cost) atTop (𝓝 (1/2)) ∧
        Nonempty (CommonTestResponses u 648) := by
  rw [full_iff_no_endpoint]
  exact not_congr (exists_congr fun u => ⟨fun h => ⟨h,lemma_4_1_common u h⟩,And.left⟩)

end YauGap.Paper
