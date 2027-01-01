module
public import R604.ActualChainExact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace R604
open Set
noncomputable section

/-- A nontrivial finite real equation has a dominant nonzero term and
another distinct term of size at least its size divided by the number
of terms. The assertion includes coefficients which vanish. -/
theorem actual_competing_terms {m:ℕ} (a:Fin m→ℝ) (hSum:∑i,a i=0)
    (hne:∃i,a i≠0):
    ∃i j:Fin m,i≠j ∧ 0 < |a i| ∧ 0 < |a j| ∧ |a j| ≤ |a i| ∧ |a i| ≤ (m:ℝ)*|a j|:=by
  classical
  obtain ⟨i0,hi0⟩:=hne
  have:Nonempty (Fin m):=⟨i0⟩
  obtain ⟨i,hi,hMax⟩:=Finset.exists_max_image Finset.univ (fun i=>|a i|) Finset.univ_nonempty
  have hPos:0 < |a i|:=(abs_pos.mpr hi0).trans_le (hMax i0 (Finset.mem_univ _))
  let T:=Finset.univ.erase i
  have hBalance:∑j∈T,a j= -a i:=by
    have h:=Finset.sum_erase_add _ (Finset.mem_univ i) (f:=a)
    change (∑j∈T,a j)+a i=∑j,a j at h
    rw [hSum] at h
    linarith
  have hT:T.Nonempty:=by
    by_contra! H
    rw [H,Finset.sum_empty] at hBalance
    have h: a i=0:=by linarith
    simp [h] at hPos
  obtain ⟨j,hj,hMaxj⟩:=Finset.exists_max_image T (fun j=>|a j|) hT
  have hComp: |a i| ≤ (m:ℝ)*|a j|:=by
    calc
      |a i| = |∑j∈T,a j|:=by rw [hBalance,abs_neg]
      _≤∑j∈T,|a j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_j∈T,|a j|:=Finset.sum_le_sum hMaxj
      _=(T.card:ℝ)*|a j|:=by rw [Finset.sum_const,nsmul_eq_mul]
      _≤(m:ℝ)*|a j|:=mul_le_mul_of_nonneg_right (by exact_mod_cast (T.card_le_univ.trans_eq (Fintype.card_fin _))) (abs_nonneg _)
  have hjpos:0 < |a j|:=by
    by_contra! hc
    have hz: |a j| = 0:=le_antisymm hc (abs_nonneg _)
    rw [hz,mul_zero] at hComp
    linarith
  exact ⟨i,j,Ne.symm (Finset.mem_erase.mp hj).1,hPos,hjpos,hMax j (Finset.mem_univ _),hComp⟩

end
end R604
