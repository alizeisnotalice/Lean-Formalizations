module
public import R572.ActualIntegerOperation
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def integerBatchRow {n d:ℕ} (k:ℕ) (e:Finset (Fin n)→ℤ) (S:↥(lowIndex n d)) : Finset (ReserveOperation n d) :=
  if S.val.card=k then operationCopies S (e S.val) else ∅
def integerBatch {n d:ℕ} (k:ℕ) (e:Finset (Fin n)→ℤ) : Finset (ReserveOperation n d) :=
  Finset.univ.biUnion (integerBatchRow (d:=d) k e)

theorem integerBatchRow_mem {n d k:ℕ} (e:Finset (Fin n)→ℤ) (S:↥(lowIndex n d)) (op:ReserveOperation n d)
    (h:op∈integerBatchRow k e S) : op.1=S∧reserveDegree op=k := by
  unfold integerBatchRow at h
  split_ifs at h with hS
  · have he:op.1=S:=(operationCopies_mem S (e S.val) op).mp h |>.1
    refine ⟨he,?_⟩
    unfold reserveDegree reserveMonomial
    rw [he,hS]
  · exact False.elim (Finset.notMem_empty _ h)

theorem integerBatch_degree {n d k:ℕ} (e:Finset (Fin n)→ℤ) (op:ReserveOperation n d)
    (h:op∈integerBatch (d:=d) k e) : reserveDegree op=k := by
  obtain ⟨S,_,hS⟩:=Finset.mem_biUnion.mp h
  exact (integerBatchRow_mem e S op hS).2

theorem integerBatchRow_disjoint {n d k:ℕ} (e:Finset (Fin n)→ℤ) {S T:↥(lowIndex n d)} (hne:S≠T) :
    Disjoint (integerBatchRow k e S) (integerBatchRow k e T) :=
  Finset.disjoint_left.mpr fun op hS hT=>hne ((integerBatchRow_mem e S op hS).1.symm.trans (integerBatchRow_mem e T op hT).1)

theorem integerBatch_card {n d k:ℕ} (hk:k≤d) (e:Finset (Fin n)→ℤ)
    (hB:∀T:Finset (Fin n),T.card≤d→(e T).natAbs≤reserveBudget n d k) :
    (integerBatch (d:=d) k e).card≤(lowIndex n d).card*reserveBudget n d k := by
  unfold integerBatch
  calc
    _ ≤ ∑ S:↥(lowIndex n d),(integerBatchRow k e S).card := Finset.card_biUnion_le
    _ ≤ ∑ S:↥(lowIndex n d),reserveBudget n d k := by
      apply Finset.sum_le_sum;intro S _
      unfold integerBatchRow
      by_cases h:S.val.card=k
      · rw [if_pos h,operationCopies_card]
        · exact hB _ (h.trans_le hk)
        · exact (hB _ (h.trans_le hk)).trans (reserveBudget_mono hk)
      · simp [h]
    _=_ := by simp

theorem integerBatch_sum_low {n d k:ℕ} (D:ReserveSystem n d) (hk:k≤d) (e:Finset (Fin n)→ℤ)
    (hB:∀T:Finset (Fin n),T.card≤d→(e T).natAbs≤reserveBudget n d k)
    (T:Finset (Fin n)) (hT:T.card≤k) :
    ∑ op∈integerBatch (d:=d) k e,D.operationInt op T=if T.card=k then e T else 0 := by
  unfold integerBatch
  rw [Finset.sum_biUnion]
  · have hRow (S:↥(lowIndex n d)):
      (∑ op∈integerBatchRow k e S,D.operationInt op T)=
        if S.val.card=k ∧ T=S.val then e S.val else 0 := by
      unfold integerBatchRow
      by_cases h:S.val.card=k
      · rw [if_pos h,operationCopies_sum_low D S (e S.val) ((hB _ (h.trans_le hk)).trans (reserveBudget_mono hk)) (h.symm ▸ hT)]
        simp [h]
      · simp [h]
    simp_rw [hRow]
    by_cases hTk:T.card=k
    · rw [if_pos hTk]
      let t:↥(lowIndex n d):=⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT.trans hk⟩⟩
      have hMain: (∑ S:↥(lowIndex n d),if S.val.card=k ∧ T=S.val then e S.val else 0)=
          ∑ S:↥(lowIndex n d),if t=S then e T else 0 := by
        apply Finset.sum_congr rfl;intro S _
        by_cases he:t=S
        · subst S
          simp [t,hTk]
        · have hn:T≠S.val:=fun h=>he (Subtype.ext h)
          simp [hn,he]
      rw [hMain,Finset.sum_ite_eq]
      simp
    · rw [if_neg hTk]
      apply Finset.sum_eq_zero;intro S _
      by_cases h:T=S.val
      · subst T; simp [hTk]
      · simp [h]
  · intro S _ T _ hne
    exact integerBatchRow_disjoint e hne

theorem integerBatch_sum_bound {n d k:ℕ} (D:ReserveSystem n d) (hk:k≤d)
    (e:Finset (Fin n)→ℤ) (hB:∀T:Finset (Fin n),T.card≤d→(e T).natAbs≤reserveBudget n d k)
    (T:Finset (Fin n)) :
    (∑ op∈integerBatch (d:=d) k e,D.operationInt op T).natAbs≤4^d*(lowIndex n d).card*reserveBudget n d k := by
  have hA:(∑ op∈integerBatch (d:=d) k e,D.operationInt op T).natAbs≤
      ∑ op∈integerBatch (d:=d) k e,(D.operationInt op T).natAbs := by
    have h:=Finset.abs_sum_le_sum_abs (s:=integerBatch (d:=d) k e) (f:=fun op=>D.operationInt op T)
    simp_rw [Int.abs_eq_natAbs,←Nat.cast_sum] at h
    exact_mod_cast h
  calc
    _≤_ := hA
    _≤∑ op∈integerBatch (d:=d) k e,4^d := Finset.sum_le_sum fun op _=>D.operationInt_bound op T
    _=(integerBatch (d:=d) k e).card*4^d := by simp
    _≤_ := by
      have H:=Nat.mul_le_mul_right (4^d) (integerBatch_card hk e hB)
      simpa [mul_assoc,mul_comm,mul_left_comm] using H

end R572
