module
public import R532.CubicStoppingCoverage

@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 6500000

theorem cubicParent_sum_length (P:Finset CubicParent)(B:ℝ)(hB:0 ≤ B)
    (hP:∀p ∈ P,-B ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ B)
    (hOrder:∀p ∈ P,∀q ∈ P,p≠q → p.hi ≤ q.lo ∨ q.hi ≤ p.lo):
    ∑p∈P,p.length ≤ 2*B:=by
  let f:=fun p:CubicParent=>Ioo p.lo p.hi
  have hDis:(↑P:Set CubicParent).PairwiseDisjoint f:=by
    intro p hp q hq hne
    change Disjoint (f p) (f q)
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hOrder p hp q hq hne with h|h <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hSub:(⋃p∈P,f p)⊆Icc (-B) B:=by
    intro x hx
    obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
    exact ⟨(hP p hp).1.trans hxp.1.le,hxp.2.le.trans (hP p hp).2.2⟩
  have H:=measure_mono (μ:=volume) hSub
  rw [measure_biUnion_finset hDis (fun p hp=>measurableSet_Ioo),Real.volume_Icc] at H
  have hA:∀p ∈ P,(volume:Measure ℝ) (f p)=ENNReal.ofReal p.length:=fun p hp=>Real.volume_Ioo
  rw [Finset.sum_congr rfl hA,←ENNReal.ofReal_sum_of_nonneg (fun p hp=>(show (0:ℝ) ≤ p.length from sub_nonneg.mpr (hP p hp).2.1))] at H
  rw [show B- -B=2*B by ring] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H

theorem cubicTileFamily_card_bound {r trim B:ℝ}(hr:0<r)(htrim:0 ≤ trim)(hB:0 ≤ B)(P:Finset CubicParent)
    (hP:∀p ∈ P,-B ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ B)
    (hOrder:∀p ∈ P,∀q ∈ P,p≠q → p.hi ≤ q.lo ∨ q.hi ≤ p.lo):
    ((cubicTileFamily r trim P).card:ℝ)*r ≤ 2*B:=by
  have hSum:=cubicParent_sum_length P B hB hP hOrder
  have hCard:∀p:CubicParent,(cubicTileParent r trim p).card=cubicTileCount r trim p:=by
    intro p
    unfold cubicTileParent
    rw [Finset.card_image_of_injective _ (fun i j h=>congrArg CubicPacketCell.index h),Finset.card_range]
  have H:(cubicTileFamily r trim P).card ≤ ∑p∈P,cubicTileCount r trim p:=by
    unfold cubicTileFamily
    exact Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl (fun p hp=>hCard p))
  calc
    _ ≤ (∑p∈P,((cubicTileCount r trim p):ℝ))*r:=mul_le_mul_of_nonneg_right (by exact_mod_cast H) hr.le
    _=∑p∈P,((cubicTileCount r trim p):ℝ)*r:=by rw [Finset.sum_mul]
    _ ≤ ∑p∈P,p.length:=Finset.sum_le_sum (fun p hp=>cubicTile_count_upper hr htrim (sub_nonneg.mpr (hP p hp).2.1))
    _ ≤ _:=hSum

/-- Packet intervals have disjoint interiors by actual parent order
and their exact consecutive integer indices. -/
theorem cubicTileFamily_order {r trim:ℝ}(hr:0<r)(htrim:0 ≤ trim)(P:Finset CubicParent)
    (hOrder:∀p ∈ P,∀q ∈ P,p≠q → p.hi ≤ q.lo ∨ q.hi ≤ p.lo):
    ∀i ∈ cubicTileFamily r trim P,∀j ∈ cubicTileFamily r trim P,i≠j →
      i.right r trim ≤ j.left r trim ∨ j.right r trim ≤ i.left r trim:=by
  intro i hi j hj hne
  have hI:=cubicTileParent_geometry hr htrim (cubicTileParent_mem.mpr ⟨rfl,(cubicTileFamily_mem.mp hi).2⟩)
  have hJ:=cubicTileParent_geometry hr htrim (cubicTileParent_mem.mpr ⟨rfl,(cubicTileFamily_mem.mp hj).2⟩)
  by_cases h:i.parent=j.parent
  · have hNe:i.index≠j.index:=by intro he;apply hne;cases i;cases j;cases h;cases he;rfl
    rcases lt_or_gt_of_ne hNe with hlt|hgt
    · left
      unfold CubicPacketCell.left CubicPacketCell.right
      have H:((i.index:ℝ)+1) ≤ j.index:=by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [h];linarith [mul_le_mul_of_nonneg_left H hr.le]
    · right
      unfold CubicPacketCell.left CubicPacketCell.right
      have H:((j.index:ℝ)+1) ≤ i.index:=by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [h];linarith [mul_le_mul_of_nonneg_left H hr.le]
  · rcases hOrder i.parent (cubicTileFamily_mem.mp hi).1 j.parent (cubicTileFamily_mem.mp hj).1 h with h|h
    · left;linarith [hI.2.1,hJ.1]
    · right;linarith [hJ.2.1,hI.1]

def cubicSubCount (w lo hi:ℝ):ℕ:=⌈(hi-lo)/w⌉₊
def cubicSubWidth (w lo hi:ℝ):ℝ:=(hi-lo)/cubicSubCount w lo hi

theorem cubicSubCount_width {w lo hi:ℝ}(hw:0<w)(hp:lo<hi):
    0<cubicSubCount w lo hi ∧ 0<cubicSubWidth w lo hi ∧ cubicSubWidth w lo hi ≤ w ∧
      cubicSubWidth w lo hi*(cubicSubCount w lo hi:ℝ)=hi-lo ∧
      (cubicSubCount w lo hi:ℝ) ≤ (hi-lo)/w+1:=by
  let m:=cubicSubCount w lo hi
  let r:=cubicSubWidth w lo hi
  have hX:0<(hi-lo)/w:=by positivity
  have hM:0<(m:ℝ):=hX.trans_le (Nat.le_ceil _)
  have hMnat:0<m:=by exact_mod_cast hM
  have hr:0<r:=by unfold r cubicSubWidth;exact div_pos (sub_pos.mpr hp) hM
  have hR:r*(m:ℝ)=hi-lo:=by unfold r cubicSubWidth;exact div_mul_cancel₀ _ hM.ne'
  have hW:r ≤ w:=(div_le_iff₀ hM).mpr (by
    have H:hi-lo ≤ (m:ℝ)*w:=(div_le_iff₀ hw).mp (Nat.le_ceil _)
    linarith)
  have hBound:(m:ℝ) ≤ (hi-lo)/w+1:=(Nat.ceil_lt_add_one hX.le).le
  exact ⟨hMnat,hr,hW,hR,hBound⟩

def cubicSubParent (w lo hi:ℝ)(τ:ℕ→ℚ)(i:ℕ):CubicParent:=
  ⟨lo+cubicSubWidth w lo hi*i,lo+cubicSubWidth w lo hi*(i+1),τ i⟩

def cubicSubdivide (w lo hi:ℝ)(τ:ℕ→ℚ):Finset CubicParent:=
  (Finset.range (cubicSubCount w lo hi)).image (cubicSubParent w lo hi τ)

theorem cubicSubdivide_card {w lo hi:ℝ}(hw:0<w)(hp:lo<hi)(τ:ℕ→ℚ):
    (cubicSubdivide w lo hi τ).card=cubicSubCount w lo hi:=by
  obtain ⟨hm,hr,hW,hR,hC⟩:=cubicSubCount_width hw hp
  unfold cubicSubdivide
  rw [Finset.card_image_of_injective _ (fun i j he=>by
    have H:=congrArg CubicParent.lo he
    unfold cubicSubParent at H
    have H':(i:ℝ)=j:=mul_left_cancel₀ hr.ne' (by linarith)
    exact_mod_cast H'),Finset.card_range]

theorem cubicSubdivide_union {w lo hi:ℝ}(hw:0<w)(hp:lo<hi)(τ:ℕ→ℚ):
    cubicParentUnion (cubicSubdivide w lo hi τ)=Icc lo hi:=by
  obtain ⟨hm,hr,hW,hR,hC⟩:=cubicSubCount_width hw hp
  calc
    _=(⋃i∈Finset.range (cubicSubCount w lo hi),Icc (lo+cubicSubWidth w lo hi*i) (lo+cubicSubWidth w lo hi*(i+1))):=?_
    _=Icc lo (lo+cubicSubWidth w lo hi*(cubicSubCount w lo hi:ℝ)):=cubicAdjacentTiles_cover lo _ hr _ hm
    _=Icc lo hi:=by rw [hR];ring_nf

  ext x;constructor
  · intro h
    obtain ⟨z,hz,hxz⟩:=Set.mem_iUnion₂.mp h
    obtain ⟨i,hi',rfl⟩:=Finset.mem_image.mp hz
    exact Set.mem_iUnion₂.mpr ⟨i,hi',hxz⟩
  · intro h
    obtain ⟨i,hi',hx⟩:=Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨cubicSubParent w lo hi τ i,Finset.mem_image_of_mem _ hi',hx⟩

theorem cubicSubdivide_geometry {w lo hi:ℝ}(hw:0<w)(hp:lo<hi)(τ:ℕ→ℚ):
    ∀p ∈ cubicSubdivide w lo hi τ,lo ≤ p.lo ∧ p.lo<p.hi ∧ p.hi ≤ hi ∧ p.length ≤ w:=by
  obtain ⟨hm,hr,hW,hR,hC⟩:=cubicSubCount_width hw hp
  intro p hp'
  obtain ⟨i,hi',rfl⟩:=Finset.mem_image.mp hp'
  have hI:((i:ℝ)+1) ≤ (cubicSubCount w lo hi:ℝ):=by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi')
  unfold cubicSubParent CubicParent.length
  exact ⟨by linarith [mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) i)],by linarith,by linarith [mul_le_mul_of_nonneg_left hI hr.le],by linarith⟩

theorem cubicSubdivide_order {w lo hi:ℝ}(hw:0<w)(hp:lo<hi)(τ:ℕ→ℚ):
    ∀p ∈ cubicSubdivide w lo hi τ,∀q ∈ cubicSubdivide w lo hi τ,p≠q → p.hi ≤ q.lo ∨ q.hi ≤ p.lo:=by
  obtain ⟨hm,hr,hW,hR,hC⟩:=cubicSubCount_width hw hp
  intro p hp' q hq hne
  obtain ⟨i,hi',rfl⟩:=Finset.mem_image.mp hp'
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
  have hij:i≠j:=fun h=>hne (by rw [h])
  rcases lt_or_gt_of_ne hij with h|h
  · left
    have H:((i:ℝ)+1) ≤ j:=by exact_mod_cast Nat.succ_le_of_lt h
    unfold cubicSubParent
    linarith [mul_le_mul_of_nonneg_left H hr.le]
  · right
    have H:((j:ℝ)+1) ≤ i:=by exact_mod_cast Nat.succ_le_of_lt h
    unfold cubicSubParent
    linarith [mul_le_mul_of_nonneg_left H hr.le]

end
end R532
