module
public import DensityHalesJewett.Packing

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance {X : Type*} : DecidableEq X := Classical.decEq X

/-- Averaging the density and union bounding lines gives the final inequality
of Section 4, for an arbitrary finite probability space of random sets.
The upper bound for the probability of each line is an explicit hypothesis. -/
theorem final_step {α ι R : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    [Fintype R] [Nonempty R] (P : R → Set (Word α ι)) {ρ ε a : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hchoice : a + ε * (1 + 3 * Fintype.card (Line α ι) / ρ) < ρ)
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a)
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ P r))
    (hline : ∀ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) ≤ 3 * ε / ρ) : False := by
  classical
  have hlow : ρ - ε ≤ mean (fun r => density (P r)) := by
    unfold density prob
    rw [mean_comm]
    simpa only [mean_const, prob] using mean_mono (fun w : Word α ι => hpoint w)
  exact final_contradiction hρ hε (by positivity) hchoice hlow
    (mean_density_le P ha hsmall hline)

end DensityHalesJewett
