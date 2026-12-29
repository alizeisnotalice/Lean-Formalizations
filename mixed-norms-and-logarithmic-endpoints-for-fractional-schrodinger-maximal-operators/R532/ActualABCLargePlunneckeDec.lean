module
public import R532.ActualABCProjectionRobust
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Petridis minimizer, with the two-step growth bound relative to the
actual chosen subset, not the whole original set. -/
theorem abc_small_plunnecke_dec (A B : Finset G) (hA : A.Nonempty)
    {K : ℝ} (hK : 0 ≤ K) (hAB : ((A+B).card : ℝ) ≤ K*A.card) :
    ∃X⊆A, X.Nonempty ∧ ((X+B+B).card : ℝ) ≤ K^2*X.card := by
  let S := A.powerset.erase ∅
  have hAm : A ∈ S := Finset.mem_erase.mpr ⟨hA.ne_empty,Finset.mem_powerset_self _⟩
  obtain ⟨X,hX,hmin⟩ := Finset.exists_min_image S (fun X => ((X+B).card:ℝ)/X.card) ⟨A,hAm⟩
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hX).1
  have hXA : X⊆A := Finset.mem_powerset.mp (Finset.mem_erase.mp hX).2
  have hx : 0 < (X.card:ℝ) := by exact_mod_cast hXne.card_pos
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hRatio : ((X+B).card:ℝ) ≤ K*X.card :=
    (div_le_iff₀ hx).mp ((hmin A hAm).trans ((div_le_iff₀ ha).mpr hAB))
  have hP : ∀Y⊆X,(X+B).card*Y.card ≤ (Y+B).card*X.card := by
    intro Y hY
    by_cases hY0 : Y=∅
    · simp [hY0]
    have hYm : Y∈S := Finset.mem_erase.mpr ⟨hY0,Finset.mem_powerset.mpr (hY.trans hXA)⟩
    have hy : 0 < (Y.card:ℝ) := by exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hY0).card_pos
    exact_mod_cast (div_le_div_iff₀ hx hy).mp (hmin Y hYm)
  have hPetr := Finset.pluennecke_petridis_inequality_add B hP
  rw [add_comm B X] at hPetr
  have hT : ((X+B+B).card:ℝ)*X.card ≤ ((X+B).card:ℝ)^2 := by
    exact_mod_cast (show (X+B+B).card*X.card ≤ (X+B).card^2 by simpa [pow_two] using hPetr)
  refine ⟨X,hXA,hXne,?_⟩
  apply (le_of_mul_le_mul_right ?_ hx)
  calc
    _ ≤ ((X+B).card:ℝ)^2 := hT
    _ ≤ (K*X.card)^2 := pow_le_pow_left₀ (by positivity) hRatio 2
    _ = _ := by ring

/-- Greedy union of genuine Petridis minimizers until half of A is
retained. No equal cardinality for the summands is needed. -/
theorem abc_large_plunnecke_dec (A B : Finset G) (hA : A.Nonempty)
    {K : ℝ} (hK : 0 ≤ K) (hAB : ((A+B).card : ℝ) ≤ K*A.card) :
    ∃X⊆A, (A.card:ℝ)/2 ≤ X.card ∧ ((X+B+B).card : ℝ) ≤ (2*K)^2*X.card := by
  let S := A.powerset.filter (fun X => ((X+B+B).card:ℝ) ≤ (2*K)^2*X.card)
  have hEmpty : (∅ : Finset G) ∈ S := by simp [S]
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅,hEmpty⟩
  obtain ⟨hXA,hXbound⟩ := Finset.mem_filter.mp hX
  have hXA' : X⊆A := Finset.mem_powerset.mp hXA
  refine ⟨X,hXA',?_ ,hXbound⟩
  by_contra hn
  let R := A\X
  have hRc : R.card = A.card-X.card := Finset.card_sdiff_of_subset hXA'
  have hRcard : (A.card:ℝ) ≤ 2*R.card := by
    have hSum : R.card+X.card=A.card := by rw [hRc]; exact Nat.sub_add_cancel (Finset.card_le_card hXA')
    have hs : (R.card:ℝ)+X.card=A.card := by exact_mod_cast hSum
    linarith
  have hRne : R.Nonempty := by
    apply Finset.card_pos.mp
    have ha : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
    have hr : 0 < (R.card:ℝ) := by linarith
    exact_mod_cast hr
  have hRsubset : R⊆A := Finset.sdiff_subset
  have hRAB : ((R+B).card:ℝ) ≤ (2*K)*R.card := by
    have hh : ((R+B).card:ℝ) ≤ ((A+B).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.add_subset_add_right hRsubset)
    exact hh.trans (hAB.trans (by nlinarith only [mul_le_mul_of_nonneg_left hRcard hK]))
  obtain ⟨Y,hYR,hYne,hYbound⟩ := abc_small_plunnecke_dec R B hRne (by positivity : 0 ≤ 2*K) hRAB
  have hDis : Disjoint X Y := Finset.disjoint_left.mpr (fun z hzX hzY => (Finset.mem_sdiff.mp (hYR hzY)).2 hzX)
  have hXYcard : (X∪Y).card=X.card+Y.card := Finset.card_union_of_disjoint hDis
  have hXYmem : X∪Y∈S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hXA' (hYR.trans hRsubset)),?_⟩
    rw [Finset.union_add,Finset.union_add,hXYcard,Nat.cast_add]
    have hC : (((X+B+B)∪(Y+B+B)).card:ℝ) ≤ ((X+B+B).card:ℝ)+((Y+B+B).card:ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  have hm := hmax (X∪Y) hXYmem
  rw [hXYcard] at hm
  have hp := hYne.card_pos
  omega

end
end R532
