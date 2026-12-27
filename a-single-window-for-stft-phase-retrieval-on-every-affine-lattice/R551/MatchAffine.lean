module

public import R551.MatchCore
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Bounded covering and uniform frequency matching for full-rank affine lattices. -/

namespace R551

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

namespace CoveredLattice

/-- A finite net of the bounded frequency slice has lifts with a common time bound. -/
theorem boundedFrequencyCorrection (Λ : CoveredLattice E F) [ProperSpace F] :
    Λ.HasBoundedFrequencyCorrection := by
  classical
  intro ε hε
  let S : Set F := {η | ∃ q : E × F, q ∈ Λ.carrier ∧ q.2 = η ∧ ‖η‖ ≤ Λ.radius}
  have hbounded : S ⊆ Metric.closedBall 0 Λ.radius := by
    rintro η ⟨q, hq, hη, hb⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have htot : TotallyBounded S :=
    (isCompact_closedBall (0 : F) Λ.radius).totallyBounded.subset hbounded
  obtain ⟨T, hTS, hTf, hcover⟩ := Metric.finite_approx_of_totallyBounded htot ε hε
  have hlift : ∀ η : T, ∃ q : E × F, q ∈ Λ.carrier ∧ q.2 = η.1 := by
    intro η
    obtain ⟨q, hq, heq, _⟩ := hTS η.2
    exact ⟨q, hq, heq⟩
  choose lift hlift_mem hlift_freq using hlift
  letI : Fintype T := hTf.fintype
  let B : ℝ := ∑ η : T, ‖(lift η).1‖
  refine ⟨B, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro q hq hfreq
  have hqS : q.2 ∈ S := ⟨q, hq, rfl, hfreq⟩
  obtain ⟨η, hηT, hball⟩ := Set.mem_iUnion₂.mp (hcover hqS)
  let η' : T := ⟨η, hηT⟩
  refine ⟨lift η', hlift_mem η', ?_, ?_⟩
  · exact Finset.single_le_sum (fun i _ => norm_nonneg (lift i).1) (Finset.mem_univ η')
  · rw [hlift_freq η']
    simpa [Metric.mem_ball, dist_eq_norm, η'] using hball

/-- The time error bound is uniform in the affine offset, prescribed time and
prescribed projected frequency, for a fixed tolerance and translation lattice. -/
theorem uniform_frequency_matching (Λ : CoveredLattice E F) [ProperSpace F]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (base : E × F) (y : E) (ν : F),
      (∃ x : E, Λ.AffinePoint base (x, ν)) →
        ∃ w : E × F, Λ.AffinePoint base w ∧ ‖w.1 - y‖ ≤ M ∧ ‖w.2 - ν‖ < ε := by
  obtain ⟨B, hB, hc⟩ := Λ.boundedFrequencyCorrection ε hε
  refine ⟨Λ.radius + B, add_nonneg Λ.radius_nonneg hB, ?_⟩
  rintro base y ν ⟨x, hx⟩
  exact Λ.frequency_matching_of_bound hc hx y

/-- Moving the origin of a covered lattice preserves its covering bound. -/
theorem affine_cover (Λ : CoveredLattice E F) (base : E × F) (y : E × F) :
    ∃ q : E × F, Λ.AffinePoint base q ∧
      ‖q.1 - y.1‖ ≤ Λ.radius ∧ ‖q.2 - y.2‖ ≤ Λ.radius := by
  obtain ⟨c, hc, ht, hf⟩ := Λ.cover (y.1 - base.1) (y.2 - base.2)
  refine ⟨c + base, ?_, ?_, ?_⟩
  · change c + base - base ∈ Λ.carrier
    simpa using hc
  · change ‖c.1 + base.1 - y.1‖ ≤ Λ.radius
    rwa [show c.1 + base.1 - y.1 = c.1 - (y.1 - base.1) by abel]
  · change ‖c.2 + base.2 - y.2‖ ≤ Λ.radius
    rwa [show c.2 + base.2 - y.2 = c.2 - (y.2 - base.2) by abel]

end CoveredLattice

section IntegerGrid

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {n : ℕ}

/-- The additive homomorphism from integer coordinates to real coordinates. -/
def integerCoordinates (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun k i := k i
  map_zero' := by ext i; simp
  map_add' k l := by ext i; simp

/-- The additive subgroup given by the integer span of the columns of `A`. -/
def integerLattice (A : (Fin n → ℝ) ≃L[ℝ] (E × F)) : AddSubgroup (E × F) :=
  (A.toLinearEquiv.toAddMonoidHom.comp (integerCoordinates n)).range

/-- Membership in the translate `base + A ℤⁿ`. -/
def FullRankAffinePoint (A : (Fin n → ℝ) ≃L[ℝ] (E × F))
    (base z : E × F) : Prop :=
  ∃ k : Fin n → ℤ, z = base + A (fun i => (k i : ℝ))

/-- Flooring the inverse coordinates gives a cover with the operator norm of
the coordinate map as a radius. -/
noncomputable def coveredIntegerLattice (A : (Fin n → ℝ) ≃L[ℝ] (E × F)) :
    CoveredLattice E F where
  carrier := integerLattice A
  radius := ‖A.toContinuousLinearMap‖
  radius_nonneg := norm_nonneg _
  cover e f := by
    let u := A.symm (e, f)
    let k : Fin n → ℤ := fun i => ⌊u i⌋
    let a := integerCoordinates n k
    have hround : ‖a - u‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      change ‖(⌊u i⌋ : ℝ) - u i‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (u i)]
    have hnorm : ‖A a - (e, f)‖ ≤ ‖A.toContinuousLinearMap‖ := by
      calc
        ‖A a - (e, f)‖ = ‖A (a - u)‖ := by rw [map_sub]; simp [u]
        _ ≤ ‖A.toContinuousLinearMap‖ * ‖a - u‖ :=
          A.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖A.toContinuousLinearMap‖ := by
          simpa using mul_le_mul_of_nonneg_left hround (norm_nonneg A.toContinuousLinearMap)
    exact ⟨A a, ⟨k, rfl⟩, (norm_fst_le _).trans hnorm, (norm_snd_le _).trans hnorm⟩

theorem coveredIntegerLattice_affinePoint_iff (A : (Fin n → ℝ) ≃L[ℝ] (E × F))
    (base z : E × F) :
    (coveredIntegerLattice A).AffinePoint base z ↔ FullRankAffinePoint A base z := by
  change (∃ k : Fin n → ℤ, A (fun i => (k i : ℝ)) = z - base) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; abel⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    abel

/-- Full-rank affine lattices have finite covering radius in time and frequency. -/
theorem fullRankAffine_cover (A : (Fin n → ℝ) ≃L[ℝ] (E × F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (base y : E × F),
      ∃ q : E × F, FullRankAffinePoint A base q ∧ ‖q.1 - y.1‖ ≤ C ∧ ‖q.2 - y.2‖ ≤ C := by
  let Λ := coveredIntegerLattice A
  refine ⟨Λ.radius, Λ.radius_nonneg, fun base y => ?_⟩
  obtain ⟨q, hq, ht, hf⟩ := Λ.affine_cover base y
  exact ⟨q, (coveredIntegerLattice_affinePoint_iff A base q).mp hq, ht, hf⟩

/-- The frequency-matching lemma of Section 2 for `base + A ℤⁿ`. -/
theorem fullRankAffine_frequency_matching (A : (Fin n → ℝ) ≃L[ℝ] (E × F))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (base : E × F) (y : E) (ν : F),
      (∃ x : E, FullRankAffinePoint A base (x, ν)) →
        ∃ w : E × F, FullRankAffinePoint A base w ∧ ‖w.1 - y‖ ≤ M ∧ ‖w.2 - ν‖ < ε := by
  letI : FiniteDimensional ℝ (E × F) :=
    FiniteDimensional.of_surjective A.toLinearEquiv.toLinearMap A.surjective
  letI : FiniteDimensional ℝ F :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ E F) LinearMap.inr_injective
  let Λ := coveredIntegerLattice A
  obtain ⟨M, hM, hmatch⟩ := Λ.uniform_frequency_matching ε hε
  refine ⟨M, hM, ?_⟩
  rintro base y ν ⟨x, hx⟩
  obtain ⟨w, hw, ht, hf⟩ := hmatch base y ν
    ⟨x, (coveredIntegerLattice_affinePoint_iff A base (x, ν)).mpr hx⟩
  exact ⟨w, (coveredIntegerLattice_affinePoint_iff A base w).mp hw, ht, hf⟩

end IntegerGrid
end R551
