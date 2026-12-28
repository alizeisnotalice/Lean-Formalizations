module
public import R564R566.MixedRadixLiteral
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

def singleBlock (m:ℕ→ℕ) (j:ℕ) (v:Fin (m j)→ℤ) : ∀ k,Fin (m k)→ℤ :=
  fun k=>if h:k=j then h.symm ▸ v else 0

theorem singleBlock_same (m:ℕ→ℕ) (j:ℕ) (v:Fin (m j)→ℤ) : singleBlock m j v j=v := by
  simp [singleBlock]

theorem singleBlock_other (m:ℕ→ℕ) (j k:ℕ) (v:Fin (m j)→ℤ) (hne:k≠j) :
    singleBlock m j v k=0 := by simp [singleBlock,hne]

theorem singleBlock_allowed (m:ℕ→ℕ) (S:∀k,Finset (Fin (m k)→ℤ)) (h0:∀k,0∈S k)
    (j:ℕ) (v:Fin (m j)→ℤ) (hv:v∈S j) :
    allowedBlockPrefix m S (j+1) (singleBlock m j v) := by
  refine ⟨?_,?_⟩
  · intro k; by_cases h:k=j
    · subst k; simpa [singleBlock] using hv
    · rw [singleBlock_other m j k v h]; exact h0 k
  · intro k hk
    exact singleBlock_other m j k v (by omega)

theorem singleBlock_code (m P:ℕ→ℕ) (j:ℕ) (v:Fin (m j)→ℤ) :
    blockPrefixCode m P (j+1) (singleBlock m j v)=blockLinearCode m P j v := by
  unfold blockPrefixCode
  rw [Fin.sum_univ_eq_sum_range (fun k=>blockLinearCode m P k (singleBlock m j v k))]
  rw [sum_range_succ]
  have hz : (∑ k∈range j,blockLinearCode m P k (singleBlock m j v k))=0 := by
    apply sum_eq_zero; intro k hk
    rw [singleBlock_other m j k v (by have :=mem_range.mp hk; omega),map_zero]
  rw [hz,zero_add,singleBlock_same]

theorem singleBlock_label (m:ℕ→ℕ) (q:CircleBlockLabels m) (h0:∀j,q j 0=0)
    (j:ℕ) (v:Fin (m j)→ℤ) :
    blockPrefixLabel m q (j+1) (singleBlock m j v)=q j v := by
  unfold blockPrefixLabel
  rw [Fin.sum_univ_eq_sum_range (fun k=>q k (singleBlock m j v k)),sum_range_succ]
  have hz : (∑ k∈range j,q k (singleBlock m j v k))=0 := by
    apply sum_eq_zero; intro k hk
    rw [singleBlock_other m j k v (by have :=mem_range.mp hk; omega),h0]
  rw [hz,zero_add,singleBlock_same]

theorem single_code_injective (m:ℕ→ℕ) (S:∀k,Finset (Fin (m k)→ℤ)) (h0:∀k,0∈S k)
    (b:ℕ→ℕ) (P₀:ℕ) (hP:0 < P₀) (hb:∀i,4*universalDigitBound m S i+1 < b i)
    {j:ℕ} {v u:Fin (m j)→ℤ} (hv:v∈S j) (hu:u∈S j)
    (he:blockLinearCode m (radixPos b P₀) j v=blockLinearCode m (radixPos b P₀) j u) : v=u := by
  have hh := arbitrary_prefix_injective m S b P₀ hP hb (j+1) (j+1)
    (singleBlock m j v) (singleBlock m j u)
    (singleBlock_allowed m S h0 j v hv) (singleBlock_allowed m S h0 j u hu) (by simpa only [singleBlock_code] using he)
  simpa only [singleBlock_same] using congrFun hh j

theorem largest_diff_coord {n:ℕ} (u v:Fin n→ℤ) (hne:u≠v) :
    ∃ i:Fin n,u i≠v i ∧ ∀ j:Fin n,i < j→u j=v j := by
  classical
  let T : Finset (Fin n) := univ.filter fun i=>u i≠v i
  have ht : T.Nonempty := by
    by_contra! hn
    apply hne
    funext i
    by_contra h
    have hi : i∈T := by simp [T,h]
    rw [hn] at hi
    simp at hi
  let i:=T.max' ht
  refine ⟨i,(mem_filter.mp (T.max'_mem ht)).2,?_⟩
  intro j hj
  by_contra hn
  exact (not_le_of_gt hj) (T.le_max' j (by simp [T,hn]))

theorem highest_single_same_gap (m:ℕ→ℕ) (S:∀k,Finset (Fin (m k)→ℤ)) (h0:∀k,0∈S k)
    (b:ℕ→ℕ) (P₀:ℕ) (hP:0 < P₀) (hb:∀i,4*universalDigitBound m S i+1 < b i)
    {j:ℕ} {v u:Fin (m j)→ℤ} (hv:v∈S j) (hu:u∈S j)
    (i:Fin (m j)) (hi:u i < v i) (hAbove:∀l:Fin (m j),i < l→u l=v l)
    (D:ℕ) (hGap:2*D≤radixPos b P₀ (blockOffset m j)) :
    (D:ℤ) < blockLinearCode m (radixPos b P₀) j v-blockLinearCode m (radixPos b P₀) j u := by
  have h := prescribed_radix_gap m S b P₀ hP hb (j+1) (j+1) (singleBlock m j v) (singleBlock m j u)
    (singleBlock_allowed m S h0 j v hv) (singleBlock_allowed m S h0 j u hu)
    j i (by simpa [singleBlock_same] using hi) ?_ D (blockOffset m j) (by unfold blockIndex; omega) hGap
  · simpa only [singleBlock_code] using h
  · intro k l hlt
    by_cases hk:k=j
    · subst k
      rw [singleBlock_same,singleBlock_same]
      symm; apply hAbove
      change i.val < l.val
      unfold blockIndex at hlt; omega
    · rw [singleBlock_other m j k v hk,singleBlock_other m j k u hk]

theorem single_same_gap (m:ℕ→ℕ) (S:∀k,Finset (Fin (m k)→ℤ)) (h0:∀k,0∈S k)
    (b:ℕ→ℕ) (P₀:ℕ) (hP:0 < P₀) (hb:∀i,4*universalDigitBound m S i+1 < b i)
    {j:ℕ} {v u:Fin (m j)→ℤ} (hv:v∈S j) (hu:u∈S j)
    (hCode:blockLinearCode m (radixPos b P₀) j u < blockLinearCode m (radixPos b P₀) j v)
    (D:ℕ) (hGap:2*D≤radixPos b P₀ (blockOffset m j)) :
    (D:ℤ) < blockLinearCode m (radixPos b P₀) j v-blockLinearCode m (radixPos b P₀) j u := by
  have hne:u≠v := fun h=>hCode.ne (congrArg _ h)
  obtain ⟨i,hi,hAbove⟩ := largest_diff_coord u v hne
  rcases lt_or_gt_of_ne hi with hlt|hgt
  · exact highest_single_same_gap m S h0 b P₀ hP hb hv hu i hlt hAbove D hGap
  · have hh := highest_single_same_gap m S h0 b P₀ hP hb hu hv i hgt
      (fun l hl=>(hAbove l hl).symm) 0 (by omega)
    omega

theorem single_later_gap (m:ℕ→ℕ) (S:∀k,Finset (Fin (m k)→ℤ)) (h0:∀k,0∈S k)
    (b:ℕ→ℕ) (P₀:ℕ) (hP:0 < P₀) (hb:∀i,4*universalDigitBound m S i+1 < b i)
    {j k:ℕ} (hjk:j < k) {v:Fin (m k)→ℤ} {u:Fin (m j)→ℤ} (hv:v∈S k) (hu:u∈S j)
    (hCode:0 < blockLinearCode m (radixPos b P₀) k v)
    (D:ℕ) (hGap:2*D≤radixPos b P₀ (blockOffset m k)) :
    (D:ℤ) < blockLinearCode m (radixPos b P₀) k v-blockLinearCode m (radixPos b P₀) j u := by
  have hne:(0:Fin (m k)→ℤ)≠v := fun he=>by rw [←he,map_zero] at hCode; omega
  obtain ⟨i,hi,hAbove⟩ := largest_diff_coord 0 v hne
  have hPos : 0 < v i := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact h
    · have hG := highest_single_same_gap m S h0 b P₀ hP hb (h0 k) hv i h
        (fun l hl=>(hAbove l hl).symm) 0 (by omega)
      rw [map_zero] at hG; omega
  have h := prescribed_radix_gap m S b P₀ hP hb (k+1) (j+1) (singleBlock m k v) (singleBlock m j u)
    (singleBlock_allowed m S h0 k v hv) (singleBlock_allowed m S h0 j u hu)
    k i ?_ ?_ D (blockOffset m k) (by unfold blockIndex; omega) hGap
  · simpa only [singleBlock_code] using h
  · rw [singleBlock_same,singleBlock_other m j k u (by omega)]
    exact hPos
  · intro l a ha
    by_cases hl:l=k
    · subst l
      rw [singleBlock_same,singleBlock_other m j k u (by omega)]
      have ht : i < a := by change i.val < a.val; unfold blockIndex at ha; omega
      exact (hAbove a ht).symm
    · have hlj:l≠j := by
        intro h; subst l
        exact (not_lt_of_ge (le_of_lt (blockIndex_separated m hjk a i))) ha
      rw [singleBlock_other m k l v hl,singleBlock_other m j l u hlj]

end PTZ.R564R566
