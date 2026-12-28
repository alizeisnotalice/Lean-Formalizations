module
public import R533.ActualAPGeometry

@[expose] public section
namespace R533.Actual
open Finset

theorem missing_lengthFour_hasAP {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4→ℤ}(hk:affineRelation (fourTuple A B H) k)(hl:relationLength k=4)
    (hm:¬∀i,k i≠0):∃j:Fin 4,affineRelation (fourTuple A B H) (apRow j):=by
  have hMem:=screenRows_complete hk.1 hl
  rw[screenRows4_exact] at hMem
  simp only[List.mem_cons,List.not_mem_nil,or_false] at hMem
  obtain ⟨hA,hAB,hBH,hcop,hSum⟩:=hn
  rcases hMem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · exact False.elim (hm (by decide))
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · refine ⟨1,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · exact False.elim (hm (by decide))
  · exact False.elim (hm (by decide))
  · refine ⟨3,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · refine ⟨2,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · refine ⟨0,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · refine ⟨0,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · refine ⟨2,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · refine ⟨3,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · exact False.elim (hm (by decide))
  · exact False.elim (hm (by decide))
  · refine ⟨1,?_⟩
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hk ⊢
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · exact False.elim (hm (by decide))
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega
  · norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk
    omega

def hasLargeAP (n:Fin 4→ℤ):Prop:=∃p q r:Fin 4,n p<n q∧n q<n r∧n q-n p=n r-n q∧4≤n q-n p

theorem actual_largeAP_iff {A B H:ℕ}(hn:normalizedTuple A B H):
    hasLargeAP (fourTuple A B H)↔∃j:Fin 4,affineRelation (fourTuple A B H) (apRow j)∧4≤apStep A B H j:=by
  obtain ⟨hA,hAB,hBH,hcop,hSum⟩:=hn
  constructor
  · rintro ⟨p,q,r,hpq,hqr,he,hstep⟩
    fin_cases p <;> fin_cases q <;> fin_cases r <;> norm_num[fourTuple] at *
    all_goals first | ((exfalso);omega) | (refine ⟨0,?_⟩;norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep];omega) | (refine ⟨1,?_⟩;norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep];omega) | (refine ⟨2,?_⟩;norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep];omega) | (refine ⟨3,?_⟩;norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep];omega)
  · rintro ⟨j,hj,hstep⟩
    fin_cases j
    · refine ⟨1,2,3,?_⟩
      norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep] at hj hstep ⊢
      omega
    · refine ⟨0,2,3,?_⟩
      norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep] at hj hstep ⊢
      omega
    · refine ⟨0,1,3,?_⟩
      norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep] at hj hstep ⊢
      omega
    · refine ⟨0,1,2,?_⟩
      norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow,apStep] at hj hstep ⊢
      omega
end R533.Actual
