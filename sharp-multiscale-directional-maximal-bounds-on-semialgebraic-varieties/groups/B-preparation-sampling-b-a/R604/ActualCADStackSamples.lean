module
public import R604.ActualCADRankedSections

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section

theorem rootRank_mono (T:Finset ℝ):Monotone (realRootRank T):=by
  intro a b hab
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans_le hab⟩

theorem rootRank_strict_of_root {T:Finset ℝ}{r t:ℝ}(hr:r∈T)(h:r<t):
    realRootRank T r<realRootRank T t:=by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans h⟩
  · intro H
    have hr':r∈T.filter (·<t):=Finset.mem_filter.mpr ⟨hr,h⟩
    rw [←H] at hr'
    exact lt_irrefl _ (Finset.mem_filter.mp hr').2

theorem root_lt_iff_rank_lt {T:Finset ℝ}{r t:ℝ}(hr:r∈T):
    r<t↔realRootRank T r<realRootRank T t:=by
  constructor
  · exact rootRank_strict_of_root hr
  · intro H
    by_contra H'
    exact H.not_ge (rootRank_mono T (le_of_not_gt H'))

theorem rankedRootValue_strict {T:Finset ℝ}{j k:ℕ}(hj:j<T.card)(hk:k<T.card)(h:j<k):
    rankedRootValue T j<rankedRootValue T k:=by
  have H1:=rankedRootValue_spec T j (realRootRank_exists T j hj)
  have H2:=rankedRootValue_spec T k (realRootRank_exists T k hk)
  apply (root_lt_iff_rank_lt H1.1).mpr
  rw [H1.2,H2.2]
  exact h

def cadFiberStackSample (T:Finset ℝ)(k:ℕ)(b:Bool):ℝ:=
  if b then rankedRootValue T k else
  if T.card=0 then 0 else
  if k=0 then rankedRootValue T 0-1 else
  if k=T.card then rankedRootValue T (k-1)+1 else
    (rankedRootValue T (k-1)+rankedRootValue T k)/2

def CADValidStackLabel (N k:ℕ)(b:Bool):Prop:=
  k≤N∧(b=true→k<N)

/-- Every valid stack label is realized by a root or one genuine open-sector
sample; the sample is explicit and handles both unbounded sectors. -/
theorem cadFiberStackSample_spec (T:Finset ℝ)(k:ℕ)(b:Bool)
    (hk:CADValidStackLabel T.card k b):
    realRootRank T (cadFiberStackSample T k b)=k ∧
    ((cadFiberStackSample T k b)∈T↔b=true):=by
  cases b with
  | true=>
    have h:=rankedRootValue_spec T k (realRootRank_exists T k (hk.2 rfl))
    exact ⟨by simpa [cadFiberStackSample] using h.2,by simp [cadFiberStackSample,h.1]⟩
  | false=>
    let t:=cadFiberStackSample T k false
    have hK:k≤T.card:=hk.1
    have hCompare:∀r∈T,r<t↔realRootRank T r<k:=by
      intro r hr
      by_cases hT:T.card=0
      · have hE: T=∅:=Finset.card_eq_zero.mp hT
        simp [hE] at hr
      by_cases hZ:k=0
      · have hr0:=rankedRootValue_spec T 0 (realRootRank_exists T 0 (by omega))
        have hmin:rankedRootValue T 0≤r:=by
          by_contra H
          have hrank:realRootRank T r<0:=by rw [←hr0.2];exact rootRank_strict_of_root hr (lt_of_not_ge H)
          omega
        dsimp [t,cadFiberStackSample]
        simp only [Bool.false_eq_true,if_false,hT,hZ,if_true]
        have H:¬r<rankedRootValue T 0-1:=by linarith
        simp [H]
      by_cases hLast:k=T.card
      · have hprev:=rankedRootValue_spec T (k-1) (realRootRank_exists T (k-1) (by omega))
        have hmax:r≤rankedRootValue T (k-1):=by
          by_contra H
          have hR:=rootRank_strict_of_root hprev.1 (lt_of_not_ge H)
          rw [hprev.2] at hR
          have hb:=realRootRank_lt_card hr
          omega
        have hR:realRootRank T r<k:=hLast▸realRootRank_lt_card hr
        have H:r<rankedRootValue T (k-1)+1:=by linarith
        have hEq:t=rankedRootValue T (k-1)+1:=by
          simp only [t,cadFiberStackSample,Bool.false_eq_true,if_false,hT,hZ,hLast,if_true]
        rw [hEq]
        exact iff_of_true H hR
      have hprev:=rankedRootValue_spec T (k-1) (realRootRank_exists T (k-1) (by omega))
      have hnext:=rankedRootValue_spec T k (realRootRank_exists T k (by omega))
      have hOrd:=rankedRootValue_strict (T:=T) (j:=k-1) (k:=k) (by omega) (by omega) (by omega)
      have hMid:t=(rankedRootValue T (k-1)+rankedRootValue T k)/2:=by
        simp [t,cadFiberStackSample,hT,hZ,hLast]
      constructor
      · intro H
        have hL:r<rankedRootValue T k:=by rw [hMid] at H;linarith
        rw [←hnext.2]
        exact rootRank_strict_of_root hr hL
      · intro H
        have hL:r≤rankedRootValue T (k-1):=by
          by_contra hh
          have hR:=rootRank_strict_of_root hprev.1 (lt_of_not_ge hh)
          rw [hprev.2] at hR
          omega
        rw [hMid]
        linarith
    have hRankEq:realRootRank T t=k:=by
      let A:=T.filter (·<t)
      have hImage:A.image (realRootRank T)=Finset.range k:=by
        ext j
        simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range,A]
        constructor
        · rintro ⟨r,⟨hr,hlt⟩,rfl⟩
          exact (hCompare r hr).mp hlt
        · intro hj
          obtain ⟨r,hr,hrj⟩:=realRootRank_exists T j (hj.trans_le hK)
          exact ⟨r,⟨hr,(hCompare r hr).mpr (hrj.symm▸hj)⟩,hrj⟩
      unfold realRootRank
      rw [←Finset.card_range k,←hImage,Finset.card_image_of_injOn]
      intro a ha b hb he
      exact realRootRank_injective_on T (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he
    have ht:t∉T:=by
      intro hMem
      by_cases hZ:k=0
      · have hT:T.card≠0:=Finset.card_ne_zero.mpr ⟨t,hMem⟩
        have h0:=rankedRootValue_spec T 0 (realRootRank_exists T 0 (by omega))
        have ht0:t=rankedRootValue T 0:= (rankedRootValue_eq hMem (hRankEq.trans hZ)).symm
        have he:t=rankedRootValue T 0-1:=by simp [t,cadFiberStackSample,hT,hZ]
        linarith
      · by_cases hL:k=T.card
        · have H:=realRootRank_lt_card hMem;omega
        · have hT:T.card≠0:=by omega
          have H:=rankedRootValue_strict (T:=T) (j:=k-1) (k:=k) (by omega) (by omega) (by omega)
          have ht0:t=rankedRootValue T k:=(rankedRootValue_eq hMem hRankEq).symm
          have he:t=(rankedRootValue T (k-1)+rankedRootValue T k)/2:=by
            simp [t,cadFiberStackSample,hT,hZ,hL]
          linarith
    exact ⟨hRankEq,by simpa [t] using ht⟩

end
end R604
