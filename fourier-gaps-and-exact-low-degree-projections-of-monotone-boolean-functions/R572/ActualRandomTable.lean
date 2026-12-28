module
public import R572.ActualThresholdFilling
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def avoidLo {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (x:Cube n) (ω:LabelSample n) : ℝ :=
  avoidance (avoidanceSet K x (weight x-1)) ω
def avoidHi {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (x:Cube n) (ω:LabelSample n) : ℝ :=
  avoidance (avoidanceSet K x (weight x)) ω

def randomFreeSet {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (ω:LabelSample n) : Finset (Cube n) :=
  Finset.univ.filter (fun x=>weight x∈Set.Icc D.l D.u ∧ avoidLo D x ω=1 ∧ avoidHi D x ω=0)
def freeIndicator {n:ℕ} (A:Finset (Cube n)) (x:Cube n) : ℝ := if x∈A then 1 else 0

def randomTable {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (ω:LabelSample n) (x:Cube n) : ℝ :=
  if weight x < D.l then 0
  else if D.u < weight x then 1
  else 1-(1-fillingValue D (weight x))*avoidLo D x ω-fillingValue D (weight x)*avoidHi D x ω

theorem weight_in_thresholdBand {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (x:Cube n) :
    weight x∈Set.Icc D.l D.u↔x∈centralBand n s := by
  have hN:weight x ≤ n := R274.hammingWeight_le x
  exact (D.band_iff _ hN).symm

theorem avoidHi_le_avoidLo {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (x:Cube n) (ω:LabelSample n) :
    avoidHi D x ω ≤ avoidLo D x ω :=
  avoidance_mono_reverse (avoidanceSet_mono (le_refl x) (Nat.sub_le _ _)) ω

theorem freeIndicator_random_eq {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (ω:LabelSample n) (x:Cube n) :
    freeIndicator (randomFreeSet D ω) x=
      if weight x∈Set.Icc D.l D.u then avoidLo D x ω-avoidHi D x ω else 0 := by
  have h:=avoidHi_le_avoidLo D x ω
  unfold freeIndicator randomFreeSet
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hx:weight x∈Set.Icc D.l D.u
  · rcases avoidance_values (avoidanceSet K x (weight x-1)) ω with hL|hL <;>
    rcases avoidance_values (avoidanceSet K x (weight x)) ω with hH|hH
    all_goals change avoidLo D x ω=_ at hL;change avoidHi D x ω=_ at hH
    all_goals simp [hx,hL,hH] at h ⊢ <;> norm_num at h
  · simp [hx]

theorem randomTable_inside {n K:ℕ} {s:ℝ} {g:Cube n → ℝ} (D:ThresholdData s K g) (ω:LabelSample n) {x:Cube n}
    (hx:weight x∈Set.Icc D.l D.u) :
    randomTable D ω x=1-(1-fillingValue D (weight x))*avoidLo D x ω-fillingValue D (weight x)*avoidHi D x ω := by
  unfold randomTable
  rw [if_neg (not_lt_of_ge hx.1),if_neg (not_lt_of_ge hx.2)]

theorem randomTable_free_value {n d K:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (ω:LabelSample n) {x:Cube n} (hx:x∈randomFreeSet D ω) :
    randomTable D ω x=fillingValue D (weight x) ∧
      fillingMargin ≤ randomTable D ω x ∧ randomTable D ω x ≤ 1-fillingMargin := by
  have H : weight x∈Set.Icc D.l D.u ∧ avoidLo D x ω=1 ∧ avoidHi D x ω=0 := by simpa [randomFreeSet] using hx
  obtain ⟨_,_,h1,h2,_⟩:=actual_filling_probability hg hs hs1 D H.1
  rw [randomTable_inside D ω H.1,H.2.1,H.2.2]
  constructor
  · ring
  · constructor <;> linarith

theorem randomTable_range_free {n d K:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (ω:LabelSample n) (x:Cube n) :
    randomTable D ω x∈Icc (0:ℝ) 1 ∧
      (x∉randomFreeSet D ω → randomTable D ω x=0∨randomTable D ω x=1) := by
  by_cases hx:weight x∈Set.Icc D.l D.u
  · rw [randomTable_inside D ω hx]
    obtain ⟨_,_,h1,h2,_⟩:=actual_filling_probability hg hs hs1 D hx
    have hε:=fillingMargin_pos
    have h:=avoidHi_le_avoidLo D x ω
    rcases avoidance_values (avoidanceSet K x (weight x-1)) ω with hL|hL <;>
      rcases avoidance_values (avoidanceSet K x (weight x)) ω with hH|hH
    all_goals change avoidLo D x ω=_ at hL;change avoidHi D x ω=_ at hH
    · simp [hL,hH] <;> norm_num
    · exfalso;linarith
    · constructor
      · rw [hL,hH];constructor <;> linarith
      · intro hn;exfalso;apply hn;simp [randomFreeSet,hx.1,hx.2,hL,hH]
    · simp [hL,hH] <;> norm_num
  · unfold randomTable
    split_ifs with hL hU
    · norm_num
    · norm_num
    · exfalso;exact hx ⟨le_of_not_gt hL,le_of_not_gt hU⟩

theorem randomTable_positive_forces_ones {n d K:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (ω:LabelSample n) {x y:Cube n}
    (hxy:x < y) (hpos:0 < randomTable D ω x) : randomTable D ω y=1 := by
  have hw:=weight_strictMono hxy
  have hxlo : D.l ≤ weight x := by
    by_contra! H
    have hh:randomTable D ω x=0 := by simp [randomTable,H]
    linarith
  have hylo:D.l ≤ weight y := by omega
  by_cases hyhi:D.u < weight y
  · simp [randomTable,not_lt_of_ge hylo,hyhi]
  · have hxB:weight x∈Set.Icc D.l D.u := ⟨hxlo,by omega⟩
    have hyB:weight y∈Set.Icc D.l D.u := ⟨hylo,by omega⟩
    have hHigh : avoidHi D x ω=0 := by
      rcases avoidance_values (avoidanceSet K x (weight x)) ω with h|h
      · exact h
      · have hHi:avoidHi D x ω=1 := h
        have hL := avoidHi_le_avoidLo D x ω
        rcases avoidance_values (avoidanceSet K x (weight x-1)) ω with h'|h'
        · change avoidLo D x ω=0 at h';linarith
        · change avoidLo D x ω=1 at h'
          rw [randomTable_inside D ω hxB,h',hHi] at hpos;linarith
    have hSub:avoidanceSet K x (weight x)⊆avoidanceSet K y (weight y-1) :=
      avoidanceSet_mono hxy.le (by omega)
    have hLow : avoidLo D y ω=0 := by
      have hh:avoidLo D y ω ≤ avoidHi D x ω := avoidance_mono_reverse hSub ω
      rw [hHigh] at hh
      rcases avoidance_values (avoidanceSet K y (weight y-1)) ω with h|h
      · exact h
      · change avoidLo D y ω=1 at h;linarith
    have hHi : avoidHi D y ω=0 := by
      have hh:=avoidHi_le_avoidLo D y ω
      rw [hLow] at hh
      rcases avoidance_values (avoidanceSet K y (weight y)) ω with h|h
      · exact h
      · change avoidHi D y ω=1 at h;linarith
    rw [randomTable_inside D ω hyB,hLow,hHi];ring

theorem randomFree_antichain {n d K:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (ω:LabelSample n) :
    isAntichain (randomFreeSet D ω) := by
  intro x hx y hy hxy
  have hx':=randomTable_free_value hg hs hs1 D ω hx
  have hy':=randomTable_free_value hg hs hs1 D ω hy
  have hε:=fillingMargin_pos
  constructor
  · intro h
    have h1:=randomTable_positive_forces_ones hg hs hs1 D ω (lt_of_le_of_ne h hxy) (by linarith [hx'.2.1])
    linarith [hy'.2.2]
  · intro h
    have h1:=randomTable_positive_forces_ones hg hs hs1 D ω (lt_of_le_of_ne h hxy.symm) (by linarith [hy'.2.1])
    linarith [hx'.2.2]

theorem randomTable_freelyFillable {n d K:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (ω:LabelSample n) :
    freelyFillable (randomTable D ω) (randomFreeSet D ω) := by
  intro h hIn hOut x y hxy
  by_cases he:x=y
  · subst y;exact le_rfl
  have hlt:=lt_of_le_of_ne hxy he
  have hε:=fillingMargin_pos
  have hBound (x:Cube n) : h x∈Icc (0:ℝ) 1 := by
    by_cases hx:x∈randomFreeSet D ω
    · exact hIn x hx
    · rw [hOut x hx];exact (randomTable_range_free hg hs hs1 D ω x).1
  by_cases hpos:0 < randomTable D ω x
  · have hy:=randomTable_positive_forces_ones hg hs hs1 D ω hlt hpos
    have hny:y∉randomFreeSet D ω := by
      intro hy'
      have H:=randomTable_free_value hg hs hs1 D ω hy'
      linarith [H.2.2]
    rw [hOut y hny,hy]
    exact (hBound x).2
  · have hnx:x∉randomFreeSet D ω := by
      intro hx
      have H:=randomTable_free_value hg hs hs1 D ω hx
      linarith [H.2.1]
    rw [hOut x hnx]
    exact (le_of_not_gt hpos).trans (hBound y).1

theorem randomTable_monotone {n d K:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (ω:LabelSample n) :
    Monotone (randomTable D ω) :=
  randomTable_freelyFillable hg hs hs1 D ω _ (fun x _=>(randomTable_range_free hg hs hs1 D ω x).1) (fun _ _=>rfl)

end R572
