module
public import R532.ActualAnnularBroadDyadic

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- At the initial dyadic level, no more than two left-end samples of
a multiplier with support length ≤ cell width can be nonzero. -/
theorem annularStep_base_bound (m F:ℝ→ℂ)(j:ℕ)(a r C B:ℝ)
    (hw:r≤annularFreqWidth j)(hs:Function.support m⊆Icc a (a+r))
    (hC:0≤C)(hB:0≤B)(hm:∀x,‖m x‖≤C)
    (hProj:∀k<2^j,‖annularFreqIntegral F j k‖≤B):
    ‖annularStepIntegral m F j‖≤2*C*B:=by
  classical
  let S:Finset ℕ:=(Finset.range (2^j)).filter (fun k=>m (annularFreqLeft j k)≠0)
  have hc:S.card≤2:=by
    by_cases h:S.Nonempty
    · let k:=S.min' h
      have hk:k∈S:=Finset.min'_mem _ _
      have hkl:annularFreqLeft j k∈Icc a (a+r):=hs (Finset.mem_filter.mp hk).2
      have hsub:S⊆{k,k+1}:=by
        intro l hl
        have hle:k≤l:=Finset.min'_le _ _ hl
        have hll:annularFreqLeft j l∈Icc a (a+r):=hs (Finset.mem_filter.mp hl).2
        have hd:(l:ℝ)*annularFreqWidth j-(k:ℝ)*annularFreqWidth j≤r:=by
          unfold annularFreqLeft at hkl hll
          linarith [hkl.1,hll.2]
        have hdist:(l:ℝ)-(k:ℝ)≤1:=by
          rw[←sub_mul] at hd
          have hp:=annularFreqWidth_pos j
          exact (le_of_mul_le_mul_right (hd.trans (by simpa only [one_mul] using hw)) hp)
        have hle':l≤k+1:=by exact_mod_cast (show (l:ℝ)≤(k:ℝ)+1 by linarith)
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp h
      rw[he];simp
  have he:annularStepIntegral m F j=∑k∈S,m (annularFreqLeft j k)*annularFreqIntegral F j k:=by
    unfold annularStepIntegral S
    rw[Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs with h
    · rfl
    · simp [not_ne_iff.mp h]
  rw[he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑k∈S,C*B:=by
      apply Finset.sum_le_sum
      intro k hk
      rw[norm_mul]
      exact mul_le_mul (hm _) (hProj k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
        (norm_nonneg _) hC
    _=(S.card:ℝ)*(C*B):=by simp
    _≤2*C*B:=by
      have H:(S.card:ℝ)≤2:=by exact_mod_cast hc
      nlinarith only [mul_le_mul_of_nonneg_right H (mul_nonneg hC hB)]

end
end R532
