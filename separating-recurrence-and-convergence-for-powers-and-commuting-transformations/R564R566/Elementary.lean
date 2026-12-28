module
public import R564R566.DirectionDefs
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566
variable {d : ℕ} {K : Type*} [CommRing K]

/-- The genuine cardinality of each fiber of nested subsets. -/
theorem elemSym_translate (k : ℕ) (x : Fin d → K) (t : K) :
    elemSym k (fun i => x i + t) =
      ∑ l ∈ range (k+1), (Nat.choose (d-l) (k-l) : K) * elemSym l x * t^(k-l) := by
  classical
  let S : Finset (Fin d) := univ
  unfold elemSym
  change (∑ U ∈ S.powersetCard k, ∏ i ∈ U, (x i+t)) =
    ∑ l ∈ range (k+1), (Nat.choose (d-l) (k-l) : K) *
      (∑ V ∈ S.powersetCard l, ∏ i ∈ V, x i) * t^(k-l)
  have h1 : ∀ U ∈ S.powersetCard k,
      (∏ i ∈ U, (x i+t)) =
      ∑ V ∈ S.powerset, if V ⊆ U then (∏ i ∈ V, x i) * t^(k-V.card) else 0 := by
    intro U hU
    rw [prod_add]
    have he : U.powerset = S.powerset.filter (· ⊆ U) := by
      ext V; simp only [mem_powerset,mem_filter]; exact ⟨fun h=>⟨h.trans (mem_powersetCard.mp hU).1,h⟩, And.right⟩
    rw [he, sum_filter]
    apply sum_congr rfl
    intro V hV; split_ifs with hsub
    · rw [prod_const,card_sdiff_of_subset hsub,(mem_powersetCard.mp hU).2]
    · rfl
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ V ∈ S.powerset,
      (∑ U ∈ S.powersetCard k, if V ⊆ U then (∏ i ∈ V, x i) * t^(k-V.card) else 0) =
        if V.card ≤ k then (Nat.choose (d-V.card) (k-V.card) : K) *
          (∏ i ∈ V,x i) * t^(k-V.card) else 0 := by
    intro V hV
    rw [← sum_filter]
    split_ifs with h
    · rw [sum_const, nsmul_eq_mul, card_filter_powersetCard_subset V S k (mem_powerset.mp hV) h]
      simp [S,mul_assoc]
    · have he : (S.powersetCard k).filter (V ⊆ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro U hU
        have hsub := (mem_filter.mp hU).2
        exact h ((card_le_card hsub).trans_eq (mem_powersetCard.mp (mem_filter.mp hU).1).2)
      simp [he]
  rw [sum_congr rfl h2]
  -- Retain only possible subset sizes; sizes larger than d contribute nothing.
  rw [← sum_filter]
  have he : (S.powerset.filter fun V => V.card ≤ k) = (range (k+1)).biUnion (S.powersetCard) := by
    ext V; simp only [mem_filter,mem_powerset, mem_biUnion,mem_range,mem_powersetCard]
    constructor
    · rintro ⟨hV,hk⟩; exact ⟨V.card,by omega,hV,rfl⟩
    · rintro ⟨l,hl,hV,hc⟩; exact ⟨hV,by omega⟩
  rw [he, sum_biUnion]
  · apply sum_congr rfl
    intro l hl
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro V hV
    rw [(mem_powersetCard.mp hV).2]
  · intro i hi j hj hij
    simp only [disjoint_left,mem_powersetCard]
    intro V hV hW
    exact hij (hV.2.symm.trans hW.2)

end PTZ.R564R566
