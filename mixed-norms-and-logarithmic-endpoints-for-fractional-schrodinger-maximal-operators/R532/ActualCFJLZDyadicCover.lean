module
public import R532.ActualCFJLZDyadicPieces

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem dyadicCell_contains (a b:ℝ)(hab:a<b){x:ℝ}(hx:x∈Ico a b)(n:ℕ):
    ∃k<2^n,x∈dyadicCell a b n k :=by
  let w:=dyadicWidth a b n
  have hw:0<w:=dyadicWidth_pos hab n
  let j:=axisKey a w x
  have hj:0 ≤ j:=by
    unfold j axisKey
    exact Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hx.1) hw.le)
  have hj':j<(2^n:ℕ):=by
    unfold j axisKey
    apply Int.floor_lt.mpr
    rw [div_lt_iff₀ hw]
    push_cast
    have he:(2:ℝ)^n*w=b-a:=by unfold w dyadicWidth;field_simp
    linarith only [hx.2,he]
  let k:=j.toNat
  have hk:(k:ℤ)=j:=Int.toNat_of_nonneg hj
  refine ⟨k,by exact_mod_cast (show (k:ℤ)<(2^n:ℕ) by rw [hk];exact hj'),?_⟩
  have H: x∈Ico (a+(j:ℝ)*w) (a+(j:ℝ)*w+w):=(axisKey_eq_iff hw a x j).mp rfl
  rw [←hk,Int.cast_natCast] at H
  change a+(k:ℝ)*w ≤ x ∧ x<a+((k:ℝ)+1)*w
  exact ⟨H.1,by nlinarith only [H.2]⟩

theorem dyadicWidth_tendsto_zero (a b:ℝ):
    Tendsto (dyadicWidth a b) atTop (𝓝 0):=by
  have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
  have he:dyadicWidth a b=fun n=>(b-a)*(1/2:ℝ)^n:=by
    funext n
    simp [dyadicWidth,div_pow,div_eq_mul_inv]
  rw [he]
  simpa using h.const_mul (b-a)

theorem dyadicCell_inside_at_fine_scale {a b c d x:ℝ}(hab:a<b)(hac:a ≤ c)(hdb:d ≤ b)
    (hx:x∈Ioo c d):
    ∃n k,k<2^n ∧ x∈dyadicCell a b n k ∧ dyadicCell a b n k⊆Ico c d :=by
  let e:=min (x-c) (d-x)
  have he:0<e:=lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  obtain ⟨n,hn⟩:=eventually_atTop.1 ((dyadicWidth_tendsto_zero a b).eventually (Iio_mem_nhds he))
  have hw:dyadicWidth a b n<e:=hn n le_rfl
  obtain ⟨k,hk,hxK⟩:=dyadicCell_contains a b hab ⟨hac.trans hx.1.le,hx.2.trans_le hdb⟩ n
  refine ⟨n,k,hk,hxK, (dyadicCell_subset_iff hab n k).mpr ?_⟩
  have h1:dyadicWidth a b n<x-c:=hw.trans_le (min_le_left _ _)
  have h2:dyadicWidth a b n<d-x:=hw.trans_le (min_le_right _ _)
  change a+(k:ℝ)*dyadicWidth a b n ≤ x ∧ x<a+((k:ℝ)+1)*dyadicWidth a b n at hxK
  constructor <;> nlinarith only [h1,h2,hxK.1,hxK.2]

/-- Every contained dyadic cell lies in a genuine maximal one, by
climbing its actual parent tree. -/
theorem maximalDyadic_cover_of_contained {a b c d:ℝ}(hab:a<b)(n k:ℕ)
    (hk:k<2^n)(hC:dyadicCell a b n k⊆Ico c d):
    ∃m l,maximalDyadic a b c d m l ∧ dyadicCell a b n k⊆dyadicCell a b m l :=by
  induction n generalizing k with
  |zero=>exact ⟨0,k,⟨hk,hC,Or.inl rfl⟩,subset_rfl⟩
  |succ n ih=>
    by_cases hP:dyadicCell a b n (k/2)⊆Ico c d
    · have hk':k/2<2^n:=by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ,mul_comm] using hk
      obtain ⟨m,l,hM,hS⟩:=ih (k/2) hk' hP
      exact ⟨m,l,hM,(dyadicCell_parent a b hab n k).trans hS⟩
    · exact ⟨n+1,k,⟨hk,hC,Or.inr (by simpa using hP)⟩,subset_rfl⟩

theorem maximalDyadic_covers_interior {a b c d:ℝ}(hab:a<b)(hac:a ≤ c)(hdb:d ≤ b):
    Ioo c d⊆⋃p:{p:ℕ×ℕ // maximalDyadic a b c d p.1 p.2},dyadicCell a b p.1.1 p.1.2 :=by
  intro x hx
  obtain ⟨n,k,hk,hxK,hC⟩:=dyadicCell_inside_at_fine_scale hab hac hdb hx
  obtain ⟨m,l,hM,hS⟩:=maximalDyadic_cover_of_contained hab n k hk hC
  exact Set.mem_iUnion.mpr ⟨⟨(m,l),hM⟩,hS hxK⟩

theorem dyadicCell_ancestor {a b:ℝ}(hab:a<b){n m:ℕ}(hm:m ≤ n)(k:ℕ):
    dyadicCell a b n k⊆dyadicCell a b m (k/2^(n-m)) :=by
  induction n generalizing m k with
  |zero=>
    have he:m=0:=by omega
    simp [he]
  |succ n ih=>
    by_cases hEq:m=n+1
    · simp [hEq]
    · have hm':m ≤ n:=by omega
      have H:=(dyadicCell_parent a b hab n k).trans (ih hm' (k/2))
      rw [Nat.div_div_eq_div_mul] at H
      have he:2*2^(n-m)=2^(n+1-m):=by rw [show n+1-m=n-m+1 by omega,pow_succ,mul_comm]
      simpa only [he] using H

theorem dyadicCell_disjoint_sameDepth {a b:ℝ}(hab:a<b)(n:ℕ){k l:ℕ}(hne:k≠l):
    Disjoint (dyadicCell a b n k) (dyadicCell a b n l) :=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hw:0<dyadicWidth a b n:=dyadicWidth_pos hab n
  rcases lt_or_gt_of_ne hne with h|h
  · have h' : (k:ℝ)+1 ≤ l:=by exact_mod_cast Nat.succ_le_of_lt h
    exact (not_lt_of_ge (hy.1.trans' (by
      nlinarith only [mul_le_mul_of_nonneg_right h' hw.le] :
        a+((k:ℝ)+1)*dyadicWidth a b n ≤ a+(l:ℝ)*dyadicWidth a b n))) hx.2
  · have h' : (l:ℝ)+1 ≤ k:=by exact_mod_cast Nat.succ_le_of_lt h
    exact (not_lt_of_ge (hx.1.trans' (by
      nlinarith only [mul_le_mul_of_nonneg_right h' hw.le] :
        a+((l:ℝ)+1)*dyadicWidth a b n ≤ a+(k:ℝ)*dyadicWidth a b n))) hy.2

theorem maximalDyadic_pairwiseDisjoint {a b c d:ℝ}(hab:a<b):
    Pairwise (fun p q:{p:ℕ×ℕ // maximalDyadic a b c d p.1 p.2}=>Disjoint
      (dyadicCell a b p.1.1 p.1.2) (dyadicCell a b q.1.1 q.1.2)) :=by
  rintro ⟨⟨n,k⟩,hp⟩ ⟨⟨m,l⟩,hq⟩ hne
  change Disjoint (dyadicCell a b n k) (dyadicCell a b m l)
  wlog h:m ≤ n generalizing m n k l
  · exact (this m l hq n k hp hne.symm (by omega :n ≤ m)).symm
  by_cases hEq:m=n
  · subst m
    have hkl:k≠l:=fun e=>hne (Subtype.ext (Prod.ext rfl e))
    exact dyadicCell_disjoint_sameDepth hab n hkl
  · let j:=k/2^(n-m)
    by_cases hJ:j=l
    · have hnm:m ≤ n-1:=by omega
      have hn:0<n:=by omega
      have hPar:=dyadicCell_ancestor hab hnm (k/2)
      have hquot:(k/2)/2^(n-1-m)=l:=by
        rw [Nat.div_div_eq_div_mul,show 2*2^(n-1-m)=2^(n-m) by rw [show n-m=n-1-m+1 by omega,pow_succ,mul_comm]]
        exact hJ
      rw [hquot] at hPar
      exact ((hp.2.2.resolve_left (Nat.ne_of_gt hn)) (hPar.trans hq.2.1)).elim
    · exact (dyadicCell_disjoint_sameDepth hab m hJ).mono (dyadicCell_ancestor hab h k) subset_rfl

end R532.CFJLZSelection
