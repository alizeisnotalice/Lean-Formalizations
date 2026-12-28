module
public import R564R566.ConvergenceSelection
public import R564R566.SingleBlockCodes
@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace PTZ.R564R566

universe convU
variable {F:ℕ→ℕ} (G:ConvergenceGeometry.{convU} F)

def geomPositions : ℕ→ℕ := radixPos G.b G.P₀

abbrev stageSample (i:ℕ) := OffsetSample.{convU} i×RecentBlank.{convU} i

def geomSample (i:ℕ) := selectedStage.{convU} (geomPositions G) i

theorem geomSample_allowed (i t:ℕ) (ht:0 < t) (hT:t ≤ convergenceM.{convU} (i+1))
    (a:stageSample.{convU} i) (ha:a∈(geomSample G i).B) :
    allowedBlockPrefix stageDim (stageDigits.{convU}) (i+2) (sampleVector i (t:ℤ) a) :=
  sampleVector_allowed i t ht hT a ((geomSample G i).support a ha)

theorem geom_sample_later (i j t s D:ℕ) (hij:i < j) (ht:0 < t) (htM:t ≤ convergenceM.{convU} (i+1))
    (hs:0 < s) (hsM:s ≤ convergenceM.{convU} (j+1))
    (a:stageSample.{convU} i) (ha:a∈(geomSample G i).B)
    (b:stageSample.{convU} j) (hb:b∈(geomSample G j).B)
    (hD:2*D ≤ geomPositions G (orderIndex j)) :
    (D:ℤ) < sampledTime (geomPositions G) j (s:ℤ) b-sampledTime (geomPositions G) i (t:ℤ) a := by
  have h1:=geomSample_allowed G i t ht htM a ha
  have h2:=geomSample_allowed G j s hs hsM b hb
  let l := Fin.last (tensorBlockDim (convergenceTable (j+1)).r (2*(convergenceTable (j+1)).p-2))
  have hGt : sampleVector i (t:ℤ) a (j+1) l < sampleVector j (s:ℤ) b (j+1) l := by
    rw [sampleVector_above _ _ _ _ (by omega),sampleVector_order_terminal]
    change (0:ℤ)<(s:ℤ)
    exact_mod_cast hs
  have hAbove (k:ℕ) (v:Fin (stageDim k)) (h:blockIndex stageDim (j+1) l < blockIndex stageDim k v) :
      sampleVector j (s:ℤ) b k v=sampleVector i (t:ℤ) a k v := by
    have hk:j+1 < k := by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hlt|rfl
      · exact (not_lt_of_ge (blockIndex_separated stageDim hlt v l).le) h
      · unfold blockIndex at h
        have hv:=v.isLt
        change v.val < tensorBlockDim (convergenceTable (j+1)).r _ + 1 at hv
        dsimp [l] at h
        omega
    rw [sampleVector_above _ _ _ _ (by omega),sampleVector_above _ _ _ _ (by omega)]
  have hGap:=prescribed_radix_gap stageDim (stageDigits.{convU}) G.b G.P₀ G.P₀_pos G.radixLarge
    (j+2) (i+2) (sampleVector j (s:ℤ) b) (sampleVector i (t:ℤ) a) h2 h1 (j+1) l hGt hAbove D
    (orderIndex j) (orderIndex_strict (show j < j+1 by omega)).le hD
  simpa only [sampleVector_code,geomPositions] using hGap

theorem geom_sample_terminal (i t s D:ℕ) (hts:t < s) (ht:0 < t) (hsM:s ≤ convergenceM.{convU} (i+1))
    (a b:stageSample.{convU} i) (ha:a∈(geomSample G i).B) (hb:b∈(geomSample G i).B)
    (hD:2*D ≤ geomPositions G (orderIndex i)) :
    (D:ℤ) < sampledTime (geomPositions G) i (s:ℤ) b-sampledTime (geomPositions G) i (t:ℤ) a := by
  have h1:=geomSample_allowed G i t ht (hts.le.trans hsM) a ha
  have h2:=geomSample_allowed G i s (by omega) hsM b hb
  let l:=Fin.last (tensorBlockDim (convergenceTable (i+1)).r (2*(convergenceTable (i+1)).p-2))
  have hGt : sampleVector i (t:ℤ) a (i+1) l < sampleVector i (s:ℤ) b (i+1) l := by
    rw [sampleVector_order_terminal,sampleVector_order_terminal]
    exact_mod_cast hts
  have hAbove (k:ℕ) (v:Fin (stageDim k)) (h:blockIndex stageDim (i+1) l < blockIndex stageDim k v) :
      sampleVector i (s:ℤ) b k v=sampleVector i (t:ℤ) a k v := by
    have hk:i+1 < k := by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hlt|rfl
      · exact (not_lt_of_ge (blockIndex_separated stageDim hlt v l).le) h
      · unfold blockIndex at h
        have hv:=v.isLt
        change v.val < tensorBlockDim (convergenceTable (i+1)).r _ + 1 at hv
        dsimp [l] at h
        omega
    rw [sampleVector_above _ _ _ _ (by omega),sampleVector_above _ _ _ _ (by omega)]
  have hGap:=prescribed_radix_gap stageDim (stageDigits.{convU}) G.b G.P₀ G.P₀_pos G.radixLarge
    (i+2) (i+2) (sampleVector i (s:ℤ) b) (sampleVector i (t:ℤ) a) h2 h1 (i+1) l hGt hAbove D
    (orderIndex i) (orderIndex_strict (show i < i+1 by omega)).le hD
  simpa only [sampleVector_code,geomPositions] using hGap

theorem geom_sample_positive (i t D:ℕ) (ht:0 < t) (htM:t ≤ convergenceM.{convU} (i+1))
    (a:stageSample.{convU} i) (ha:a∈(geomSample G i).B)
    (hD:2*D ≤ geomPositions G (orderIndex i)) :
    (D:ℤ) < sampledTime (geomPositions G) i (t:ℤ) a := by
  have h1:=geomSample_allowed G i t ht htM a ha
  let z : ∀j,Fin (stageDim j)→ℤ := fun _=>0
  have hz : allowedBlockPrefix stageDim (stageDigits.{convU}) 0 z := ⟨stageDigits_zero,fun _ _=>rfl⟩
  let l:=Fin.last (tensorBlockDim (convergenceTable (i+1)).r (2*(convergenceTable (i+1)).p-2))
  have hGt : z (i+1) l < sampleVector i (t:ℤ) a (i+1) l := by
    rw [sampleVector_order_terminal]
    change (0:ℤ)<(t:ℤ)
    exact_mod_cast ht
  have hAbove (k:ℕ) (v:Fin (stageDim k)) (h:blockIndex stageDim (i+1) l < blockIndex stageDim k v) :
      sampleVector i (t:ℤ) a k v=z k v := by
    have hk:i+1 < k := by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hlt|rfl
      · exact (not_lt_of_ge (blockIndex_separated stageDim hlt v l).le) h
      · unfold blockIndex at h
        have hv:=v.isLt
        change v.val < tensorBlockDim (convergenceTable (i+1)).r _ + 1 at hv
        dsimp [l] at h
        omega
    rw [sampleVector_above _ _ _ _ (by omega)]
  have hGap:=prescribed_radix_gap stageDim (stageDigits.{convU}) G.b G.P₀ G.P₀_pos G.radixLarge
    (i+2) 0 (sampleVector i (t:ℤ) a) z h1 hz (i+1) l hGt hAbove D
    (orderIndex i) (orderIndex_strict (show i < i+1 by omega)).le hD
  have hzcode : blockPrefixCode stageDim (radixPos G.b G.P₀) 0 z=0 := by simp [blockPrefixCode]
  rw [hzcode,sub_zero,sampleVector_code] at hGap
  exact hGap

theorem geom_sample_same_abs_gap (i t D:ℕ) (ht:0 < t) (htM:t ≤ convergenceM.{convU} (i+1))
    (a b:stageSample.{convU} i) (ha:a∈(geomSample G i).B) (hb:b∈(geomSample G i).B)
    (hab:a≠b) (hD:2*D ≤ geomPositions G (orderIndex i)) :
    (D:ℤ) < |sampledTime (geomPositions G) i (t:ℤ) b-sampledTime (geomPositions G) i (t:ℤ) a| := by
  classical
  let x:=sampleVector i (t:ℤ) a
  let y:=sampleVector i (t:ℤ) b
  have hx:=geomSample_allowed G i t ht htM a ha
  have hy:=geomSample_allowed G i t ht htM b hb
  have hs:a.2≠b.2 := fun he=>hab ((geomSample G i).uniqueColumn a ha b hb he)
  have hd : x i≠y i := by
    intro he
    have h := congrFun he (Fin.last (tensorBlockDim (convergenceTable i).r (2*(convergenceTable i).p-2)))
    change sampleVector i (t:ℤ) a i _=sampleVector i (t:ℤ) b i _ at h
    rw [sampleVector_order_recent,sampleVector_order_recent] at h
    exact hs (Fin.ext (by omega))
  let S:Finset ℕ := (range (i+2)).filter (fun j=>x j≠y j)
  have hi:i∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩
  let j:=S.max' ⟨i,hi⟩
  have hJ : j∈S := S.max'_mem _
  have hji : i ≤ j := S.le_max' _ hi
  have hdiff : x j≠y j := (mem_filter.mp hJ).2
  have hSame (k:ℕ) (hk:j < k) : x k=y k := by
    by_cases h:k < i+2
    · by_contra hn
      exact (not_le_of_gt hk) (S.le_max' k (mem_filter.mpr ⟨mem_range.mpr h,hn⟩))
    · simp [x,y,sampleVector_above _ _ _ _ (by omega : i+2≤k)]
  obtain ⟨l,hl,hAbove⟩:=largest_diff_coord (x j) (y j) hdiff
  have hAll (k:ℕ) (v:Fin (stageDim k)) (hv:blockIndex stageDim j l < blockIndex stageDim k v) : x k v=y k v := by
    rcases lt_trichotomy k j with hk|rfl|hk
    · exact False.elim ((not_lt_of_ge (blockIndex_separated stageDim hk v l).le) hv)
    · apply hAbove
      unfold blockIndex at hv
      exact Fin.lt_iff_val_lt_val.mpr (by omega)
    · rw [hSame k hk]
  have hL : orderIndex i ≤ blockIndex stageDim j l := by
    by_contra! hn
    have he:=hAll i (Fin.last (tensorBlockDim (convergenceTable i).r (2*(convergenceTable i).p-2))) hn
    change sampleVector i (t:ℤ) a i _=sampleVector i (t:ℤ) b i _ at he
    rw [sampleVector_order_recent,sampleVector_order_recent] at he
    exact hs (Fin.ext (by omega))
  rcases lt_or_gt_of_ne hl with hlt|hgt
  · have hg:=prescribed_radix_gap stageDim (stageDigits.{convU}) G.b G.P₀ G.P₀_pos G.radixLarge
      (i+2) (i+2) y x hy hx j l hlt (fun k v hv=>(hAll k v hv).symm) D (orderIndex i) hL hD
    have hg' : (D:ℤ)<sampledTime (geomPositions G) i (t:ℤ) b-sampledTime (geomPositions G) i (t:ℤ) a := by
      simpa only [x,y,sampleVector_code,geomPositions] using hg
    exact hg'.trans_le (le_abs_self _)
  · have hg:=prescribed_radix_gap stageDim (stageDigits.{convU}) G.b G.P₀ G.P₀_pos G.radixLarge
      (i+2) (i+2) x y hx hy j l hgt hAll D (orderIndex i) hL hD
    have hg' : (D:ℤ)<sampledTime (geomPositions G) i (t:ℤ) a-sampledTime (geomPositions G) i (t:ℤ) b := by
      simpa only [x,y,sampleVector_code,geomPositions] using hg
    exact hg'.trans_le (by rw [←neg_sub];exact neg_le_abs _)

end PTZ.R564R566
