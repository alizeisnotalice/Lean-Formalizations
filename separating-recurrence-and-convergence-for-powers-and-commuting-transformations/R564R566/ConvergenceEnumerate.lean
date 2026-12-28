module
public import R564R566.ConvergenceOrdering
public import R564R566.RectangularSequence
@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace PTZ.R564R566

universe convU
variable {F:ℕ → ℕ} (G:ConvergenceGeometry.{convU} F)

def geomPlan : RectPlan where
  m i:=convergenceM.{convU} (i+1)
  b i:=(geomSample G i).B.card
  m_pos i:=convergenceM_pos.{convU} (i+1)
  b_pos i:=(geomSample G i).nonempty.card_pos

def geomGroup (i t:ℕ) : Finset ℕ :=
  (geomSample G i).B.image (fun a=>(sampledTime (geomPositions G) i (t+1:ℕ) a).toNat)

theorem geomGroup_positive (i t:ℕ) (ht:t < (geomPlan G).m i) (n:ℕ) (hn:n∈geomGroup G i t) : 0 < n := by
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hn
  have hg:=geom_sample_positive G i (t+1) 0 (by omega) (by exact ht) a ha (by omega)
  omega

theorem geomGroup_card (i t:ℕ) (ht:t < (geomPlan G).m i) : (geomGroup G i t).card=(geomPlan G).b i := by
  unfold geomGroup
  apply card_image_iff.mpr
  intro a ha b hb he
  by_contra hn
  have hGap:=geom_sample_same_abs_gap G i (t+1) 0 (by omega) ht a b ha hb hn (by omega)
  have h1:=geom_sample_positive G i (t+1) 0 (by omega) ht a ha (by omega)
  have h2:=geom_sample_positive G i (t+1) 0 (by omega) ht b hb (by omega)
  have he' := congrArg (fun n:ℕ=>(n:ℤ)) he
  rw [Int.toNat_of_nonneg h1.le,Int.toNat_of_nonneg h2.le] at he'
  rw [he',sub_self,abs_zero] at hGap
  omega

def geomEntry (i t s:ℕ) : ℕ :=
  if ht:t < (geomPlan G).m i then
    if hs:s < (geomPlan G).b i then
      (geomGroup G i t).orderEmbOfFin (geomGroup_card G i t ht) ⟨s,hs⟩
    else 0
  else 0

theorem geomEntry_mem (i t s:ℕ) (ht:t < (geomPlan G).m i) (hs:s < (geomPlan G).b i) :
    geomEntry G i t s∈geomGroup G i t := by
  unfold geomEntry
  rw [dif_pos ht,dif_pos hs]
  exact orderEmbOfFin_mem _ _ _

theorem geomEntry_strict (i t s s':ℕ) (ht:t < (geomPlan G).m i)
    (hs:s < s') (hs':s' < (geomPlan G).b i) : geomEntry G i t s < geomEntry G i t s' := by
  unfold geomEntry
  rw [dif_pos ht,dif_pos (hs.trans hs'),dif_pos ht,dif_pos hs']
  exact ((geomGroup G i t).orderEmbOfFin (geomGroup_card G i t ht)).strictMono hs

def geomSequence : ℕ → ℕ := (geomPlan G).concat (geomEntry G)

theorem geomSequence_mem (n:ℕ) :
    geomSequence G n∈geomGroup G ((geomPlan G).stage n) ((geomPlan G).groupAt n) :=
  geomEntry_mem G _ _ _ ((geomPlan G).groupAt_lt n) ((geomPlan G).entryAt_lt n)

theorem geomSequence_positive (n:ℕ) : 0 < geomSequence G n :=
  geomGroup_positive G _ _ ((geomPlan G).groupAt_lt n) _ (geomSequence_mem G n)

theorem geomStart_le_rankBudget (i:ℕ) :
    (geomPlan G).start (i+1) ≤ rankBudget.{convU} (i+1) := by
  unfold RectPlan.start rankBudget RectPlan.len
  have h (j:ℕ) : (geomPlan G).m j*(geomPlan G).b j ≤ stageVolumeBound.{convU} (j+1) := by
    change convergenceM.{convU} (j+1)*(geomSample G j).B.card ≤ _
    exact Nat.mul_le_mul_left _ (by simpa [stageVolumeBound] using (geomSample G j).cardLe)
  refine (sum_le_sum (fun j (_:j∈range (i+1))=>h j)).trans ?_
  rw [sum_range_succ' (f:=stageVolumeBound.{convU})]
  omega

theorem geomPosition_gap (i q:ℕ) (h:q ≤ rankBudget.{convU} (i+1)) :
    2*F q ≤ geomPositions G (orderIndex i) :=
  ((convergenceGapRequest_bound.{convU} F (show i+1 ≤ orderIndex i+1 by have :=stage_index_le i;omega) h).trans
    (G.gapLarge (orderIndex i))).le

theorem geomSequence_first : F 1 < geomSequence G 0 := by
  let R:=geomPlan G
  have hN:=geomSequence_mem G 0
  obtain ⟨a,ha,he⟩:=mem_image.mp hN
  have hR : 1 ≤ rankBudget.{convU} (R.stage 0+1) := by unfold rankBudget;omega
  have hg:=geom_sample_positive G (R.stage 0) (R.groupAt 0+1) (F 1) (by omega) (R.groupAt_lt 0) a ha
    (geomPosition_gap G _ _ hR)
  rw [←he]
  exact_mod_cast (show (F 1:ℤ)<((sampledTime (geomPositions G) (R.stage 0) (R.groupAt 0+1:ℕ) a).toNat:ℤ) by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ sampledTime (geomPositions G) (R.stage 0) (R.groupAt 0+1:ℕ) a)]
    exact hg)

theorem geomGroup_later_gap (i j t s n N D:ℕ) (hij:i < j) (ht:t < (geomPlan G).m i)
    (hs:s < (geomPlan G).m j) (hn:n∈geomGroup G i t) (hN:N∈geomGroup G j s)
    (hD:2*D ≤ geomPositions G (orderIndex j)) : D < N-n := by
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hn
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hN
  have hp1:=geom_sample_positive G i (t+1) 0 (by omega) ht a ha (by omega)
  have hp2:=geom_sample_positive G j (s+1) 0 (by omega) hs b hb (by omega)
  have h:=geom_sample_later G i j (t+1) (s+1) D hij (by omega) ht (by omega) hs a ha b hb hD
  omega

theorem geomGroup_terminal_gap (i t s n N D:ℕ) (hts:t < s) (hs:s < (geomPlan G).m i)
    (hn:n∈geomGroup G i t) (hN:N∈geomGroup G i s)
    (hD:2*D ≤ geomPositions G (orderIndex i)) : D < N-n := by
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hn
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hN
  have ht:t < (geomPlan G).m i := hts.trans hs
  have hp1:=geom_sample_positive G i (t+1) 0 (by omega) ht a ha (by omega)
  have hp2:=geom_sample_positive G i (s+1) 0 (by omega) hs b hb (by omega)
  have h:=geom_sample_terminal G i (t+1) (s+1) D (by omega) (by omega) hs a b ha hb hD
  omega

theorem geomGroup_internal_gap (i t n N D:ℕ) (h:n < N) (ht:t < (geomPlan G).m i)
    (hn:n∈geomGroup G i t) (hN:N∈geomGroup G i t)
    (hD:2*D ≤ geomPositions G (orderIndex i)) : D < N-n := by
  obtain ⟨a,ha,he⟩:=mem_image.mp hn
  obtain ⟨b,hb,hf⟩:=mem_image.mp hN
  have hp1:=geom_sample_positive G i (t+1) 0 (by omega) ht a ha (by omega)
  have hp2:=geom_sample_positive G i (t+1) 0 (by omega) ht b hb (by omega)
  have hne:a≠b := fun hab=>by subst b;omega
  have hA:=geom_sample_same_abs_gap G i (t+1) D (by omega) ht a b ha hb hne hD
  have hPos : 0 ≤ sampledTime (geomPositions G) i (t+1:ℕ) b-sampledTime (geomPositions G) i (t+1:ℕ) a := by
    omega
  rw [abs_of_nonneg hPos] at hA
  omega

theorem geomSequence_gap (n N:ℕ) (hn:n < N) :
    F N < geomSequence G N-geomSequence G n := by
  let R:=geomPlan G
  have hnMem := geomSequence_mem G n
  have hNMem := geomSequence_mem G N
  have hr : N ≤ rankBudget.{convU} (R.stage N+1) := (R.stage_lt N).le.trans (geomStart_le_rankBudget G (R.stage N))
  have hD := geomPosition_gap G (R.stage N) N hr
  have ht := R.groupAt_lt n
  have hs := R.groupAt_lt N
  rcases lt_or_eq_of_le (R.stage_monotone hn.le) with hlt|he
  · exact geomGroup_later_gap G _ _ _ _ _ _ _ hlt ht hs hnMem hNMem hD
  · rcases R.concat_same_stage_order hn he with hlt|⟨hts,hss⟩
    · rw [he] at hnMem
      exact geomGroup_terminal_gap G _ _ _ _ _ _ hlt hs hnMem hNMem hD
    · have hEntry : geomSequence G n < geomSequence G N := by
        unfold geomSequence RectPlan.concat
        change geomEntry G (R.stage n) (R.groupAt n) (R.entryAt n) <
          geomEntry G (R.stage N) (R.groupAt N) (R.entryAt N)
        rw [he,hts]
        exact geomEntry_strict G _ _ _ _ hs hss (R.entryAt_lt N)
      rw [he,hts] at hnMem
      exact geomGroup_internal_gap G _ _ _ _ _ hEntry hs hnMem hNMem hD

theorem geomSequence_strict : StrictMono (geomSequence G) := by
  intro n N hn
  have h:=geomSequence_gap G n N hn
  omega

end PTZ.R564R566
