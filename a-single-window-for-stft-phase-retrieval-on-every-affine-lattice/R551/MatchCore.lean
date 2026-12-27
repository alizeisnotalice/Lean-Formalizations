module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
The matching argument uses the covering property and a uniformly bounded
frequency correction. Both hypotheses are proved for full-rank affine
lattices in `R551.MatchAffine`.
-/

namespace R551

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A subgroup of time-frequency space with a coordinatewise bounded
fundamental-domain property. -/
structure CoveredLattice (E F : Type*) [AddCommGroup E] [AddCommGroup F]
    [Norm E] [Norm F] where
  carrier : AddSubgroup (E × F)
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  cover : ∀ e : E, ∀ f : F, ∃ q : E × F, q ∈ carrier ∧
    ‖q.1 - e‖ ≤ radius ∧ ‖q.2 - f‖ ≤ radius

namespace CoveredLattice

variable (Λ : CoveredLattice E F)

/-- The finite correction table obtained from the bounded frequency slice of
the lattice.  `bound ε` is the largest time coordinate among its finitely
many chosen lifts. -/
def HasBoundedFrequencyCorrection : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
    ∀ q : E × F, q ∈ Λ.carrier → ‖q.2‖ ≤ Λ.radius →
      ∃ c : E × F, c ∈ Λ.carrier ∧ ‖c.1‖ ≤ B ∧ ‖q.2 - c.2‖ < ε

/-- A point of the affine translate of the lattice. -/
def AffinePoint (base : E × F) (z : E × F) : Prop := z - base ∈ Λ.carrier

/-- A single correction table gives the matching bound simultaneously for every
affine offset, time point and projected frequency. -/
theorem frequency_matching_of_bound {ε B : ℝ}
    (hcor : ∀ q : E × F, q ∈ Λ.carrier → ‖q.2‖ ≤ Λ.radius →
      ∃ c : E × F, c ∈ Λ.carrier ∧ ‖c.1‖ ≤ B ∧ ‖q.2 - c.2‖ < ε)
    {base z : E × F} (hz : Λ.AffinePoint base z) (y : E) :
    ∃ w : E × F, Λ.AffinePoint base w ∧
      ‖w.1 - y‖ ≤ Λ.radius + B ∧ ‖w.2 - z.2‖ < ε := by
  obtain ⟨q, hq, htime, hfreq⟩ := Λ.cover (y - z.1) 0
  obtain ⟨c, hc, hct, hcf⟩ := hcor q hq (by simpa using hfreq)
  refine ⟨z + q - c, ?_, ?_, ?_⟩
  · change z + q - c - base ∈ Λ.carrier
    rw [show z + q - c - base = (z - base) + q - c by abel]
    exact Λ.carrier.sub_mem (Λ.carrier.add_mem hz hq) hc
  · change ‖z.1 + q.1 - c.1 - y‖ ≤ Λ.radius + B
    rw [show z.1 + q.1 - c.1 - y = q.1 - (y - z.1) - c.1 by abel]
    exact (norm_sub_le _ _).trans (add_le_add htime hct)
  · change ‖z.2 + q.2 - c.2 - z.2‖ < ε
    rwa [show z.2 + q.2 - c.2 - z.2 = q.2 - c.2 by abel]

/-- Pointwise version of matching from a bounded frequency correction property. -/
theorem frequency_matching
    (hcor : Λ.HasBoundedFrequencyCorrection)
    {base z : E × F} (hz : Λ.AffinePoint base z)
    {ε : ℝ} (hε : 0 < ε) (y : E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ w : E × F,
      Λ.AffinePoint base w ∧
      ‖w.1 - y‖ ≤ Λ.radius + B ∧ ‖w.2 - z.2‖ < ε := by
  obtain ⟨B, hB, hcorr⟩ := hcor ε hε
  exact ⟨B, hB, Λ.frequency_matching_of_bound hcorr hz y⟩

/-- A direct version indexed by a frequency in the projection of the affine
lattice.  The frequency is specified by giving a witness in the projection. -/
theorem frequency_matching_projection
    (hcor : Λ.HasBoundedFrequencyCorrection)
    (base : E × F) {ν : F}
    (hν : ∃ x : E, Λ.AffinePoint base (x, ν))
    {ε : ℝ} (hε : 0 < ε) (y : E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ w : E × F,
      Λ.AffinePoint base w ∧
      ‖w.1 - y‖ ≤ Λ.radius + B ∧ ‖w.2 - ν‖ < ε := by
  obtain ⟨x, hx⟩ := hν
  exact Λ.frequency_matching hcor hx hε y

end CoveredLattice
end R551
