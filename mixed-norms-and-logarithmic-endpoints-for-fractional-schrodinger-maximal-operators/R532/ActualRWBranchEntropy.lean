module
public import R532.ActualRWBranchInput

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchStages (F:Finset (ℕ×ℕ)):Finset ℕ:=F.biUnion (fun p=>Finset.Ico p.1 p.2)

theorem rwBranchStages_disjoint (F:Finset (ℕ×ℕ))
    (hD:(↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Set.Ioo (p.1:ℝ) (p.2:ℝ))):
    (↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Finset.Ico p.1 p.2):=by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  have hP:=Finset.mem_Ico.mp hj
  have hQ:=Finset.mem_Ico.mp hj'
  have H:=hD hp hq hne
  have hz1:(j:ℝ)+1/2∈Set.Ioo (p.1:ℝ) p.2:=by
    have h1:(p.1:ℝ) ≤ j:=by exact_mod_cast hP.1
    have h2:(j:ℝ)+1 ≤ p.2:=by exact_mod_cast (show j+1 ≤ p.2 by omega)
    exact ⟨by linarith,by linarith⟩
  have hz2:(j:ℝ)+1/2∈Set.Ioo (q.1:ℝ) q.2:=by
    have h1:(q.1:ℝ) ≤ j:=by exact_mod_cast hQ.1
    have h2:(j:ℝ)+1 ≤ q.2:=by exact_mod_cast (show j+1 ≤ q.2 by omega)
    exact ⟨by linarith,by linarith⟩
  exact Set.disjoint_left.mp H hz1 hz2

theorem rwBranchStages_sub (F:Finset (ℕ×ℕ)) (N:ℕ) (hF:∀p∈F,p.2 ≤ N):
    rwBranchStages F⊆Finset.range N:=by
  intro j hj
  obtain ⟨p,hp,hjp⟩:=Finset.mem_biUnion.mp hj
  exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hjp).2.trans_le (hF p hp))

theorem rwBranchStages_card (F:Finset (ℕ×ℕ))
    (hD:(↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Set.Ioo (p.1:ℝ) (p.2:ℝ))):
    (rwBranchStages F).card=∑p∈F,(p.2-p.1):=by
  unfold rwBranchStages
  rw [Finset.card_biUnion (rwBranchStages_disjoint F hD)]
  simp only [Nat.card_Ico]

theorem rwBranchStages_missing_volume (F:Finset (ℕ×ℕ)) (N:ℕ)
    (hF:∀p∈F,p.2 ≤ N):
    ((Finset.range N \ rwBranchStages F).card:ℝ≥0∞) ≤
      volume (Set.Icc (0:ℝ) N \ ⋃p∈F,Set.Icc (p.1:ℝ) (p.2:ℝ)):=by
  let J:=Finset.range N \ rwBranchStages F
  let G:ℕ→Set ℝ:=fun j=>Set.Ioo (j:ℝ) (j+1)
  have hDisj:(↑J:Set ℕ).PairwiseDisjoint G:=by
    intro j hj k hk hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hn with h|h
    · have h':(j:ℝ)+1 ≤ k:=by exact_mod_cast (show j+1 ≤ k by omega)
      exact (not_lt_of_ge (h'.trans hy.1.le)) hx.2
    · have h':(k:ℝ)+1 ≤ j:=by exact_mod_cast (show k+1 ≤ j by omega)
      exact (not_lt_of_ge (h'.trans hx.1.le)) hy.2
  have hS:(⋃j∈J,G j)⊆Set.Icc (0:ℝ) N \ ⋃p∈F,Set.Icc (p.1:ℝ) p.2:=by
    intro x hx
    obtain ⟨j,hj,hxj⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨hjN,hjS⟩:=Finset.mem_sdiff.mp hj
    have hjN':(j:ℝ)+1 ≤ N:=by exact_mod_cast (show j+1 ≤ N by simpa using hjN)
    change x∈Set.Ioo (j:ℝ) (j+1) at hxj
    refine ⟨⟨(Nat.cast_nonneg j).trans hxj.1.le,hxj.2.le.trans hjN'⟩,?_⟩
    intro h
    obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp h
    have h1:p.1 ≤ j:=by
      by_contra! hh
      have H:(j:ℝ)+1 ≤ p.1:=by exact_mod_cast (show j+1 ≤ p.1 by omega)
      exact (not_lt_of_ge (H.trans hxp.1)) hxj.2
    have h2:j < p.2:=by
      by_contra! hh
      have H:(p.2:ℝ) ≤ j:=by exact_mod_cast hh
      exact (not_lt_of_ge (hxp.2.trans H)) hxj.1
    exact hjS (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_Ico.mpr ⟨h1,h2⟩⟩)
  refine le_trans ?_ (measure_mono hS)
  rw [measure_biUnion_finset hDisj (fun _ _=>measurableSet_Ioo)]
  change (J.card:ℝ≥0∞) ≤ ∑j∈J,volume (Set.Ioo (j:ℝ) (j+1))
  simp only [Real.volume_Ioo,add_sub_cancel_left,ENNReal.ofReal_one,Finset.sum_const,nsmul_one] <;> exact le_rfl

theorem rwBranch_sum_Ico_diff (f:ℕ→ℝ){c d:ℕ}(hcd:c ≤ d):
    ∑j∈Finset.Ico c d,(f (j+1)-f j)=f d-f c:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hcd
  induction n with
  | zero=>simp
  | succ n IH =>
    rw [Nat.add_succ,Finset.sum_Ico_succ_top (show c ≤ c+n by omega),IH (by omega)]
    ring

/-- Exact loss of scales and branching mass for the selected disjoint
integer intervals. No entropy or telescoping premise is imposed. -/
theorem rwBranchStages_entropy (F:Finset (ℕ×ℕ)) (N:ℕ) (f:ℕ→ℝ)
    (hF:∀p∈F,p.1 ≤ p.2∧p.2 ≤ N)
    (hD:(↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Set.Ioo (p.1:ℝ) (p.2:ℝ)))
    (hStep:∀j < N,0 ≤ f (j+1)-f j∧f (j+1)-f j ≤ 2)
    {B:ℝ}(hB:0 ≤ B)
    (hCov:volume (Set.Icc (0:ℝ) N \ ⋃p∈F,Set.Icc (p.1:ℝ) (p.2:ℝ)) ≤ ENNReal.ofReal B):
    (N:ℝ)-B ≤ ∑p∈F,((p.2:ℝ)-p.1) ∧
      f N-f 0-2*B ≤ ∑p∈F,(f p.2-f p.1):=by
  let S:=rwBranchStages F
  let J:=Finset.range N\S
  have hS:S⊆Finset.range N:=rwBranchStages_sub F N (fun p hp=>(hF p hp).2)
  have hC:(J.card:ℝ) ≤ B:=by
    have H:((J.card:ℝ≥0∞))≤ENNReal.ofReal B:=(rwBranchStages_missing_volume F N (fun p hp=>(hF p hp).2)).trans hCov
    rw [←ENNReal.ofReal_natCast] at H
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp H
  have hCard:N=S.card+J.card:=by
    have H:=Finset.card_sdiff_add_card_eq_card hS
    change J.card+S.card=(Finset.range N).card at H
    rw [Finset.card_range] at H
    omega
  have hSCard:S.card=∑p∈F,(p.2-p.1):=rwBranchStages_card F hD
  have hRealCard:(S.card:ℝ)=∑p∈F,((p.2:ℝ)-p.1):=by
    rw [hSCard,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun p hp=>Nat.cast_sub (hF p hp).1)
  constructor
  · have H:(N:ℝ)=(S.card:ℝ)+(J.card:ℝ):=by exact_mod_cast hCard
    linarith
  · let a:ℕ→ℝ:=fun j=>f (j+1)-f j
    have hTot:∑j∈Finset.range N,a j=f N-f 0:=by
      rw [←Nat.Ico_zero_eq_range]
      exact rwBranch_sum_Ico_diff f (Nat.zero_le N)
    have hSum:(∑j∈S,a j)+(∑j∈J,a j)=∑j∈Finset.range N,a j:=by
      have H:=Finset.sum_sdiff hS (f:=a)
      change (∑j∈J,a j)+(∑j∈S,a j)=_ at H
      rwa [add_comm] at H
    have hSsum:∑j∈S,a j=∑p∈F,(f p.2-f p.1):=by
      unfold S rwBranchStages
      rw [Finset.sum_biUnion (rwBranchStages_disjoint F hD)]
      exact Finset.sum_congr rfl (fun p hp=>rwBranch_sum_Ico_diff f (hF p hp).1)
    have hJsum:∑j∈J,a j≤2*(J.card:ℝ):=by
      exact (Finset.sum_le_sum (fun j hj=>(hStep j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)).2)).trans_eq (by simp [mul_comm,J])
    linarith

end
end R532
