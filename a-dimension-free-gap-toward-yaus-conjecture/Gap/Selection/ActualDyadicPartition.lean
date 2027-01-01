module

public import Gap.Selection.ActualDyadicBandOccupation

@[expose] public noncomputable section

open Filter Set Function MeasureTheory
open scoped ENNReal Topology

namespace YauGap.Selection

def logarithmicDyadicBands {X : Type*} (g : X → ℝ) (j : ℤ) : Set X :=
  {x | (j:ℝ)*Real.log 2 ≤ g x ∧ g x < ((j:ℝ)+1)*Real.log 2}

theorem logarithmicDyadicBands_measurable {X : Type*} [MeasurableSpace X]
    {g : X → ℝ} (hg : Measurable g) (j : ℤ) : MeasurableSet (logarithmicDyadicBands g j) :=
  (measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const)

theorem logarithmicDyadicBands_unique {X : Type*} (g : X → ℝ) {x : X} {j : ℤ}
    (hx : x ∈ logarithmicDyadicBands g j) :
    ⌊g x/Real.log 2⌋ = j := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact Int.floor_eq_iff.2 ⟨(le_div_iff₀ h).2 hx.1,(div_lt_iff₀ h).2 hx.2⟩

theorem logarithmicDyadicBands_disjoint {X : Type*} (g : X → ℝ) :
    Pairwise (Disjoint on logarithmicDyadicBands g) := by
  intro i j hij
  refine disjoint_left.2 fun x hi hj => hij ?_
  exact (logarithmicDyadicBands_unique g hi).symm.trans (logarithmicDyadicBands_unique g hj)

theorem logarithmicDyadicBands_cover {X : Type*} (g : X → ℝ) :
    (⋃ j,logarithmicDyadicBands g j) = univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  refine ⟨⌊g x/Real.log 2⌋,?_⟩
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF := Int.floor_eq_iff.1 (show ⌊g x/Real.log 2⌋ = ⌊g x/Real.log 2⌋ from rfl)
  exact ⟨(le_div_iff₀ h).1 hF.1,(div_lt_iff₀ h).1 hF.2⟩

theorem logarithmicDyadicBands_abs {X : Type*} (g : X → ℝ) {x : X} {j : ℤ}
    (hx : x ∈ logarithmicDyadicBands g j) : |g x-(j:ℝ)*Real.log 2| ≤ Real.log 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith only [hx.2]

end YauGap.Selection
