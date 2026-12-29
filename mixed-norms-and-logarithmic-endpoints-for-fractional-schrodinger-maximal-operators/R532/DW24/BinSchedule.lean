module
public import R532.DW24.BranchProfile
public import R532.OS29.BranchLengthGain

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def dwThreshold (J j:ℕ):ℝ:=3*(j:ℝ)/J

def dwBinStart (J m:ℕ)(f:ℕ → ℝ)(j:ℕ):ℕ:=dwContact m f (dwThreshold J j)

def dwBinLength (J m:ℕ)(f:ℕ → ℝ)(j:ℕ):ℝ:=(dwBinStart J m f (j+1):ℝ)-dwBinStart J m f j

theorem dwThreshold_mono (J:ℕ):Monotone (dwThreshold J):=by
  intro i j hij
  unfold dwThreshold
  gcongr

theorem dwThreshold_step {J:ℕ}(hJ:0 < J)(j:ℕ):
    dwThreshold J (j+1)=dwThreshold J j+3/J:=by
  unfold dwThreshold
  push_cast
  rw [←add_div];congr 1;ring

theorem dwBinStart_mono (J m:ℕ)(f:ℕ → ℝ):Monotone (dwBinStart J m f):=
  (dwContact_mono m f).comp (dwThreshold_mono J)

theorem dwBinLength_nonneg (J m:ℕ)(f:ℕ → ℝ)(j:ℕ):0 ≤ dwBinLength J m f j:=by
  unfold dwBinLength
  exact sub_nonneg.mpr (by exact_mod_cast dwBinStart_mono J m f (show j ≤ j+1 by omega))

theorem dwBinStart_le (J m:ℕ)(f:ℕ → ℝ)(j:ℕ):dwBinStart J m f j ≤ m:=(dwContact_spec m f _).1

theorem dwBin_disjoint (J m:ℕ)(f:ℕ → ℝ){i j:ℕ}(hij:i≠j):
    dwBinStart J m f (i+1) ≤ dwBinStart J m f j∨dwBinStart J m f (j+1) ≤ dwBinStart J m f i:=by
  rcases lt_or_gt_of_ne hij with h|h
  · exact Or.inl (dwBinStart_mono J m f (by omega))
  · exact Or.inr (dwBinStart_mono J m f (by omega))

theorem dwBin_start_zero {J m:ℕ}{f:ℕ → ℝ}(h:∀j ≤ m,f 0 ≤ f j):
    dwBinStart J m f 0=0:=by
  unfold dwBinStart dwThreshold
  simp only [Nat.cast_zero,mul_zero,zero_div]
  exact dwContact_zero h

theorem dwBin_end {J m:ℕ}{f:ℕ → ℝ}(hJ:0 < J)
    (h:∀i ≤ m,∀j ≤ m,i ≤ j → f j-f i ≤ 2*((j:ℝ)-i)):
    dwBinStart J m f J=m:=by
  unfold dwBinStart
  have hθ:dwThreshold J J=3:=by unfold dwThreshold;field_simp [show (J:ℝ)≠0 by exact_mod_cast hJ.ne']
  rw [hθ]
  exact dwContact_upper_end (by norm_num) h

theorem dwBin_length_sum {J m:ℕ}{f:ℕ → ℝ}(hJ:0 < J)(hMono:∀j ≤ m,f 0 ≤ f j)
    (hLip:∀i ≤ m,∀j ≤ m,i ≤ j → f j-f i ≤ 2*((j:ℝ)-i)):
    ∑j∈Finset.range J,dwBinLength J m f j=m:=by
  unfold dwBinLength
  rw [Finset.sum_range_sub (fun i=>(dwBinStart J m f i:ℝ)) J,dwBin_end hJ hLip,dwBin_start_zero hMono]
  simp

theorem dwBin_sum_bounded_interval {J m:ℕ}{f:ℕ → ℝ}(S:Finset ℕ){a b:ℝ}(hab:a ≤ b)
    (h:∀j∈S,a ≤ dwBinStart J m f j ∧ (dwBinStart J m f (j+1):ℝ) ≤ b):
    ∑j∈S,dwBinLength J m f j ≤ b-a:=by
  let S':=S.filter (fun j=>dwBinStart J m f j < dwBinStart J m f (j+1))
  have hEq:∑j∈S',dwBinLength J m f j=∑j∈S,dwBinLength J m f j:=by
    dsimp [S']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hh:dwBinStart J m f j < dwBinStart J m f (j+1)
    · simp [hh]
    · have he:dwBinStart J m f j=dwBinStart J m f (j+1):=le_antisymm (dwBinStart_mono J m f (show j ≤ j+1 by omega)) (le_of_not_gt hh)
      simp [hh,dwBinLength,he]
  rw [←hEq]
  have hBound:∀j∈S',a ≤ (dwBinStart J m f j:ℝ) ∧ (dwBinStart J m f j:ℝ) < dwBinStart J m f (j+1) ∧ 
      (dwBinStart J m f (j+1):ℝ) ≤ b:=by
    intro j hj
    exact ⟨(h j (Finset.mem_filter.mp hj).1).1,by exact_mod_cast (Finset.mem_filter.mp hj).2,
      (h j (Finset.mem_filter.mp hj).1).2⟩
  have hDisj:(↑S':Set ℕ).PairwiseDisjoint (fun j=>Ioo (dwBinStart J m f j:ℝ) (dwBinStart J m f (j+1):ℝ)):=by
    intro i hi j hj hne
    rcases dwBin_disjoint J m f hne with h|h
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hh:(dwBinStart J m f (i+1):ℝ) ≤ dwBinStart J m f j:=by exact_mod_cast h
      linarith [hx.2,hy.1]
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hh:(dwBinStart J m f (j+1):ℝ) ≤ dwBinStart J m f i:=by exact_mod_cast h
      linarith [hx.1,hy.2]
  exact monotone_interval_sum id monotone_id _ _ S' hab hBound hDisj

def dwGoodBins (J m q:ℕ)(f:ℕ → ℝ)(s κ:ℝ):Finset ℕ:=
    (Finset.range J).filter (fun j=>j < q ∧ s-2*(3/J:ℝ) ≤ dwThreshold J j ∧ κ*m ≤ dwBinLength J m f j)

/-- Actual good/bad decomposition. Finite monotone contact minima
give exact local supporting slopes. Low slopes lie in a short prefix
by the literal global covering lower bound; high slopes are a short
suffix if the terminal gain branch fails. Short bins cost only Jκ. -/
theorem dw_good_bins_energy {J m q:ℕ}{f:ℕ → ℝ}{s η κ:ℝ}(hJ:0 < J)(hm:0 < m)(hq:q ≤ J)
    (hη:0 ≤ η)(hκ:0 < κ)(h0:f 0=0)
    (hMono:∀j ≤ m,f 0 ≤ f j)
    (hLip:∀i ≤ m,∀j ≤ m,i ≤ j → f j-f i ≤ 2*((j:ℝ)-i))
    (hLow:∀j ≤ m,s*(j:ℝ)-η*m ≤ f j)
    (hTail:(m:ℝ)-dwBinStart J m f q ≤ Real.sqrt η*m):
    let G:=dwGoodBins J m q f s κ
    let loss:=η/(3/J:ℝ)+Real.sqrt η+J*κ
    (∀j∈G,dwBinStart J m f j < dwBinStart J m f (j+1) ∧ 
      dwBinStart J m f (j+1) ≤ m) ∧ 
    (∀j∈G,κ*m ≤ dwBinLength J m f j) ∧ 
    (∑j∈G,dwBinLength J m f j) ≥ (m:ℝ)-loss*m ∧ 
    (∑j∈G,dwThreshold J j*dwBinLength J m f j) ≥ f m-(3/J:ℝ)*m-2*loss*m:=by
  intro G loss
  let h:ℝ:=3/J
  let a:=dwBinStart J m f
  let len:=dwBinLength J m f
  let S:=Finset.range J
  let Lo:=S.filter (fun j=>dwThreshold J j < s-2*h)
  let Hi:=S.filter (fun j=>q ≤ j)
  let Sh:=S.filter (fun j=>len j < κ*m)
  have hh:0 < h:=div_pos (by norm_num) (by exact_mod_cast hJ)
  have hl0:0 ≤ loss:=by dsimp [loss];positivity
  have hG:∀j∈G,j < J ∧ j < q ∧ s-2*h ≤ dwThreshold J j ∧ κ*m ≤ len j:=by
    intro j hj
    have hh:=Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp hh.1,hh.2⟩
  have hGL:∀j∈G,a j < a (j+1) ∧ a (j+1) ≤ m:=by
    intro j hj
    have hp:0 < len j:=(mul_pos hκ (by exact_mod_cast hm)).trans_le (hG j hj).2.2.2
    refine ⟨?_,dwBinStart_le J m f _⟩
    exact_mod_cast (sub_pos.mp hp)
  have hLo:∀j∈Lo,(a (j+1):ℝ) ≤ η/h*m:=by
    intro j hj
    have hθ:dwThreshold J (j+1) < s-h:=by
      rw [dwThreshold_step hJ]
      exact (by have hh:dwThreshold J j < s-2*h:=(Finset.mem_filter.mp hj).2;change _+h < _;linarith)
    have hMin:=(dwContact_spec m f (dwThreshold J (j+1))).2.1 0 (Nat.zero_le m)
    change f (a (j+1))-dwThreshold J (j+1)*a (j+1) ≤ f 0-dwThreshold J (j+1)*(0:ℕ) at hMin
    rw [h0,Nat.cast_zero,mul_zero,sub_zero] at hMin
    have hLower:=hLow (a (j+1)) (dwBinStart_le J m f _)
    have hPos:0 ≤ (a (j+1):ℝ):=Nat.cast_nonneg _
    have hmul:=mul_le_mul_of_nonneg_right hθ.le hPos
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hh).mpr
    nlinarith only [hMin,hLower,hmul]
  have hLoSum:∑j∈Lo,len j ≤ η/h*m:=by
    have H:=dwBin_sum_bounded_interval Lo (show 0 ≤ η/h*m by positivity)
      (fun j hj=>⟨Nat.cast_nonneg _,hLo j hj⟩)
    simpa only [sub_zero] using H
  have hHiSum:∑j∈Hi,len j ≤ Real.sqrt η*m:=by
    have H:=dwBin_sum_bounded_interval Hi (show (a q:ℝ) ≤ m by exact_mod_cast dwBinStart_le J m f q)
      (fun j hj=>⟨by exact_mod_cast dwBinStart_mono J m f (Finset.mem_filter.mp hj).2,
        by exact_mod_cast dwBinStart_le J m f _⟩)
    exact H.trans hTail
  have hShSum:∑j∈Sh,len j ≤ J*(κ*m):=by
    calc
      _ ≤ ∑j∈Sh,κ*m:=Finset.sum_le_sum fun j hj=>(Finset.mem_filter.mp hj).2.le
      _=(Sh.card:ℝ)*(κ*m):=by simp [nsmul_eq_mul]
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range J)) (by positivity)
  have hBad:∑j∈S.filter (fun j=>j∉G),len j ≤ loss*m:=by
    have hSubset:S.filter (fun j=>j∉G) ⊆ Lo∪Hi∪Sh:=by
      intro j hj
      obtain ⟨hjS,hjg⟩:=Finset.mem_filter.mp hj
      by_cases hlow:dwThreshold J j < s-2*h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS,hlow⟩))
      by_cases hhigh:q ≤ j
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjS,hhigh⟩))
      · have hshort:len j < κ*m:=by
          by_contra! hlong
          exact hjg (Finset.mem_filter.mpr ⟨hjS,lt_of_not_ge hhigh,le_of_not_gt hlow,hlong⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjS,hshort⟩)
    have hNon:∀j,0 ≤ len j:=dwBinLength_nonneg J m f
    calc
      _ ≤ ∑j∈Lo∪Hi∪Sh,len j:=Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun j _ _=>hNon j)
      _ ≤ (∑j∈Lo,len j)+(∑j∈Hi,len j)+(∑j∈Sh,len j):=by
        have union_bound (U V:Finset ℕ):∑j∈U∪V,len j ≤ (∑j∈U,len j)+(∑j∈V,len j):=by
          have he:U∪V=(U\V)∪V:=by ext x;simp
          have hd:Disjoint (U\V) V:=Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hx).2 hy)
          rw [he,Finset.sum_union hd]
          exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun j _ _=>hNon j)) _
        have h1:=union_bound Lo Hi
        have h2:=union_bound (Lo∪Hi) Sh
        linarith only [h1,h2]
      _ ≤ _:=by
        change _ ≤ (η/h+Real.sqrt η+J*κ)*m
        nlinarith only [hLoSum,hHiSum,hShSum]
  have hLength: (m:ℝ)-loss*m ≤ ∑j∈G,len j:=by
    have hSum:=dwBin_length_sum hJ hMono hLip
    have hEq:=Finset.sum_filter_add_sum_filter_not S (fun j=>j∈G) len
    have he:S.filter (fun j=>j∈G)=G:=by ext j; simp only [Finset.mem_filter];exact ⟨And.right,fun hj=>⟨(Finset.mem_filter.mp hj).1,hj⟩⟩
    rw [he] at hEq
    change (∑j∈G,len j)+(∑j∈S.filter (fun j=>j∉G),len j)=_ at hEq
    change (∑j∈S,len j)=m at hSum
    linarith only [hEq,hSum,hBad]
  have hUpper:∀j∈G,f (a (j+1))-f (a j) ≤ (dwThreshold J j+h)*len j:=by
    intro j hj
    have H:=dwContact_interval (m:=m) (f:=f) (dwThreshold_mono J (show j ≤ j+1 by omega))
    have hh:=H.2.2.2
    change f (a (j+1))-f (a j) ≤ dwThreshold J (j+1)*len j at hh
    rwa [dwThreshold_step hJ] at hh
  have hGoodEnt:∑j∈G,(f (a (j+1))-f (a j)) ≤ (∑j∈G,dwThreshold J j*len j)+h*(∑j∈G,len j):=by
    simpa only [add_mul,Finset.sum_add_distrib,Finset.mul_sum] using Finset.sum_le_sum hUpper
  have hBadEnt:∑j∈S.filter (fun j=>j∉G),(f (a (j+1))-f (a j)) ≤ 2*loss*m:=by
    calc
      _ ≤ ∑j∈S.filter (fun j=>j∉G),2*len j:=Finset.sum_le_sum fun j hj=>hLip _ (dwBinStart_le _ _ _ _) _ (dwBinStart_le _ _ _ _) (dwBinStart_mono J m f (by omega))
      _=2*(∑j∈S.filter (fun j=>j∉G),len j):=by rw [Finset.mul_sum]
      _ ≤ _:= (mul_le_mul_of_nonneg_left hBad (by norm_num)).trans_eq (by ring)
  have hEntTotal:(∑j∈S,(f (a (j+1))-f (a j)))=f m:=by
    dsimp [S]
    rw [Finset.sum_range_sub (fun j=>f (a j)) J,show a J=m from dwBin_end hJ hLip,show a 0=0 from dwBin_start_zero hMono,h0,sub_zero]
  have hEq:=Finset.sum_filter_add_sum_filter_not S (fun j=>j∈G) (fun j=>f (a (j+1))-f (a j))
  have he:S.filter (fun j=>j∈G)=G:=by ext j; simp only [Finset.mem_filter];exact ⟨And.right,fun hj=>⟨(Finset.mem_filter.mp hj).1,hj⟩⟩
  rw [he,hEntTotal] at hEq
  have hLenUpper:∑j∈G,len j ≤ m:=(Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _=>dwBinLength_nonneg _ _ _ _)).trans_eq (dwBin_length_sum hJ hMono hLip)
  have h:=mul_le_mul_of_nonneg_left hLenUpper hh.le
  refine ⟨hGL,fun j hj=>(hG j hj).2.2.2,hLength,?_⟩
  linarith only [hGoodEnt,hBadEnt,hEq,h]

end
end R532.OS29
