module
public import R532.ActualCFJLZDyadicMaximum

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def dyadicWidth (a b:ℝ)(n:ℕ):ℝ:=(b-a)/(2:ℝ)^n
def dyadicCell (a b:ℝ)(n k:ℕ):Set ℝ :=
  Ico (a+(k:ℝ)*dyadicWidth a b n) (a+((k:ℝ)+1)*dyadicWidth a b n)

theorem dyadicWidth_pos {a b:ℝ}(hab:a<b)(n:ℕ):0<dyadicWidth a b n :=
  div_pos (sub_pos.mpr hab) (pow_pos (by norm_num) _)

theorem dyadicWidth_double (a b:ℝ)(n:ℕ):dyadicWidth a b n=2*dyadicWidth a b (n+1):=by
  unfold dyadicWidth
  rw [pow_succ]
  ring

theorem dyadicCell_subset_iff {a b c d:ℝ}(hab:a<b)(n k:ℕ):
    dyadicCell a b n k⊆Ico c d ↔
      c ≤ a+(k:ℝ)*dyadicWidth a b n ∧ a+((k:ℝ)+1)*dyadicWidth a b n ≤ d :=
  Set.Ico_subset_Ico_iff (by linarith [dyadicWidth_pos hab n])

theorem dyadicCell_parent_union (a b:ℝ)(n k:ℕ)(hab:a<b):
    dyadicCell a b n k=dyadicCell a b (n+1) (2*k)∪dyadicCell a b (n+1) (2*k+1):=by
  have hw:=dyadicWidth_pos hab (n+1)
  unfold dyadicCell
  rw [dyadicWidth_double a b n]
  push_cast
  have h1:a+(k:ℝ)*(2*dyadicWidth a b (n+1))=a+(2*(k:ℝ))*dyadicWidth a b (n+1):=by ring
  have h2:a+((k:ℝ)+1)*(2*dyadicWidth a b (n+1))=a+(2*(k:ℝ)+1+1)*dyadicWidth a b (n+1):=by ring
  rw [h1,h2]
  exact (Set.Ico_union_Ico_eq_Ico (by nlinarith only [hw]) (by nlinarith only [hw])).symm

theorem dyadicCell_parent (a b:ℝ)(hab:a<b)(n k:ℕ):
    dyadicCell a b (n+1) k⊆dyadicCell a b n (k/2) :=by
  have hq:k=2*(k/2) ∨ k=2*(k/2)+1:=by omega
  rw [dyadicCell_parent_union a b n (k/2) hab]
  rcases hq with h|h
  · exact h ▸ Set.subset_union_left
  · exact h ▸ Set.subset_union_right

/-- Maximal contained dyadic intervals. For positive depth the parent
fails containment, so its sibling must fail containment. -/
def maximalDyadic (a b c d:ℝ)(n k:ℕ):Prop :=
  k<2^n ∧ dyadicCell a b n k⊆Ico c d ∧
    (n=0∨¬dyadicCell a b (n-1) (k/2)⊆Ico c d)

theorem maximalDyadic_sibling {a b c d:ℝ}(hab:a<b){n k:ℕ}(hn:0<n)
    (h:maximalDyadic a b c d n k):
    if k%2=0 then ¬dyadicCell a b n (k+1)⊆Ico c d
    else ¬dyadicCell a b n (k-1)⊆Ico c d :=by
  have hp:¬dyadicCell a b (n-1) (k/2)⊆Ico c d:=h.2.2.resolve_left (Nat.ne_of_gt hn)
  rw [dyadicCell_parent_union a b (n-1) (k/2) hab,
    show n-1+1=n by omega,Set.union_subset_iff] at hp
  by_cases he:k%2=0
  · rw [if_pos he]
    intro H
    have h1:2*(k/2)=k:=by omega
    have h2:2*(k/2)+1=k+1:=by omega
    rw [h1] at hp
    exact hp ⟨h.2.1,H⟩
  · rw [if_neg he]
    intro H
    have h1:2*(k/2)=k-1:=by omega
    have h2:2*(k/2)+1=k:=by omega
    rw [h1,show k-1+1=k by omega] at hp
    exact hp ⟨H,h.2.1⟩

/-- Containment at one depth is consecutive by actual endpoint
inequalities. -/
theorem dyadicCell_contiguous {a b c d:ℝ}(hab:a<b)(n:ℕ){i j k:ℕ}
    (hi:dyadicCell a b n i⊆Ico c d)(hk:dyadicCell a b n k⊆Ico c d)(hij:i ≤ j)(hjk:j ≤ k):
    dyadicCell a b n j⊆Ico c d :=by
  rw [dyadicCell_subset_iff hab] at hi hk ⊢
  have hw:0<dyadicWidth a b n:=dyadicWidth_pos hab n
  refine ⟨hi.1.trans ?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast hij) hw.le]
  · apply le_trans _ hk.2
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add (show (j:ℝ) ≤ k by exact_mod_cast hjk) (le_rfl : (1:ℝ)≤1)) hw.le]

/-- At most two maximal pieces of every actual length. -/
theorem maximalDyadic_count {a b c d:ℝ}(hab:a<b)(n:ℕ):
    ((Finset.range (2^n)).filter (fun k=>maximalDyadic a b c d n k)).card ≤ 2 :=by
  let S:Finset ℕ:=(Finset.range (2^n)).filter (fun k=>dyadicCell a b n k⊆Ico c d)
  let M:Finset ℕ:=(Finset.range (2^n)).filter (fun k=>maximalDyadic a b c d n k)
  have hsub:M⊆S:=fun k hk=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.2.1⟩
  by_cases hn:n=0
  · have H:M.card ≤ (Finset.range (2^n)).card:=Finset.card_filter_le _ _
    have H0:M.card≤1:=by simpa [hn] using H
    exact H0.trans (by norm_num)
  · by_cases hS:S.Nonempty
    · let i:=S.min' hS
      let j:=S.max' hS
      have hi:S.min' hS∈S:=Finset.min'_mem _ _
      have hj:S.max' hS∈S:=Finset.max'_mem _ _
      have hMin:i∈S:=hi
      have hMax:j∈S:=hj
      have hM:M⊆{i,j}:=by
        intro k hk
        have hkS:=hsub hk
        have hlo:i ≤ k:=Finset.min'_le _ _ hkS
        have hhi:k ≤ j:=Finset.le_max' _ _ hkS
        have hContain:dyadicCell a b n k⊆Ico c d:=(Finset.mem_filter.mp hkS).2
        have hMi:maximalDyadic a b c d n k:=(Finset.mem_filter.mp hk).2
        by_contra! H
        have hne:k≠i ∧ k≠j:=by simpa using H
        have hSib:=maximalDyadic_sibling hab (Nat.pos_of_ne_zero hn) hMi
        have hiC:dyadicCell a b n i⊆Ico c d:=(Finset.mem_filter.mp hMin).2
        have hjC:dyadicCell a b n j⊆Ico c d:=(Finset.mem_filter.mp hMax).2
        by_cases hpar:k%2=0
        · rw [if_pos hpar] at hSib
          exact hSib (dyadicCell_contiguous hab n hiC hjC (by omega : i ≤ k+1) (by omega : k+1 ≤ j))
        · rw [if_neg hpar] at hSib
          exact hSib (dyadicCell_contiguous hab n hiC hjC (by omega : i ≤ k-1) (by omega : k-1 ≤ j))
      exact (Finset.card_le_card hM).trans (by
        calc
          ({i,j}:Finset ℕ).card≤({j}:Finset ℕ).card+1:=Finset.card_insert_le _ _
          _=2:=by simp)
    · have hM:M=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun h=>hS (h.mono hsub))
      change M.card ≤ 2
      simp [hM]

end R532.CFJLZSelection
