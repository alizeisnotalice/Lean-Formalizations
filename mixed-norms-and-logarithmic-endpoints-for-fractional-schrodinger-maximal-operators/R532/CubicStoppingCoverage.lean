module
public import R532.CubicStoppingGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 6500000

theorem cubicAdjacentTiles_cover (x r:ℝ)(hr:0<r)(m:ℕ)(hm:0<m):
    (⋃i∈Finset.range m,Icc (x+r*i) (x+r*(i+1)))=Icc x (x+r*m):=by
  induction m with
  | zero=>omega
  | succ m ih=>
    rw [Finset.range_add_one,Finset.set_biUnion_insert]
    by_cases hm0:m=0
    · subst m
      simp
    · rw [ih (Nat.pos_of_ne_zero hm0)]
      ext y
      simp only [Set.mem_union,Set.mem_Icc,Nat.cast_succ]
      have hM:0 ≤ r*(m:ℝ):=by positivity
      constructor
      · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith
      · rintro ⟨h1,h2⟩
        by_cases h:y ≤ x+r*m
        · right;exact ⟨h1,h⟩
        · left;exact ⟨by linarith,h2⟩

def cubicParentUnion (P:Finset CubicParent):Set ℝ:=⋃p∈P,p.interval
def cubicPacketUnion (r trim:ℝ)(Q:Finset CubicPacketCell):Set ℝ:=⋃i∈Q,i.interval r trim

theorem cubicParentUnion_measurable (P:Finset CubicParent):MeasurableSet (cubicParentUnion P):=
  Finset.measurableSet_biUnion P (fun p hp=>measurableSet_Icc)

theorem cubicPacketUnion_measurable (r trim:ℝ)(Q:Finset CubicPacketCell):MeasurableSet (cubicPacketUnion r trim Q):=
  Finset.measurableSet_biUnion Q (fun p hp=>measurableSet_Icc)

theorem cubicTileParent_union {r trim:ℝ}(hr:0<r)(p:CubicParent)(hm:0<cubicTileCount r trim p):
    cubicPacketUnion r trim (cubicTileParent r trim p)=Icc (p.lo+trim) (p.lo+trim+r*cubicTileCount r trim p):=by
  rw [←cubicAdjacentTiles_cover (p.lo+trim) r hr (cubicTileCount r trim p) hm]
  ext x;constructor
  · intro hx
    obtain ⟨i,hi,hxi⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨hParent,hIndex⟩:=cubicTileParent_mem.mp hi
    exact Set.mem_iUnion₂.mpr ⟨i.index,Finset.mem_range.mpr hIndex,by simpa [CubicPacketCell.interval,CubicPacketCell.left,CubicPacketCell.right,hParent] using hxi⟩
  · intro hx
    obtain ⟨i,hi,hxi⟩:=Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨⟨p,i⟩,cubicTileParent_mem.mpr ⟨rfl,Finset.mem_range.mp hi⟩,hxi⟩

theorem cubicTileFamily_subset {r trim:ℝ}(hr:0<r)(htrim:0 ≤ trim)(P:Finset CubicParent):
    cubicPacketUnion r trim (cubicTileFamily r trim P)⊆cubicParentUnion P:=by
  intro x hx;obtain ⟨i,hi,hxi⟩:=Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨i.parent,(cubicTileFamily_mem.mp hi).1,cubicTileFamily_inside hr htrim P i hi hxi⟩

theorem cubicParent_lost_measure {r trim:ℝ}(hr:0<r)(htrim:0 ≤ trim)(p:CubicParent)(hp:p.lo ≤ p.hi):
    (volume:Measure ℝ) (p.interval \ cubicPacketUnion r trim (cubicTileParent r trim p)) ≤ ENNReal.ofReal (2*trim+r):=by
  let m:=cubicTileCount r trim p
  have hLen:=cubicTile_count_lower (trim:=trim) hr p
  by_cases hm:0<m
  · rw [cubicTileParent_union hr p hm]
    let s:=p.lo+trim
    let t:=s+r*m
    have hT:p.lo ≤ s∧s ≤ t∧t ≤ p.hi:=by
      have hLen':(m:ℝ)*r ≤ p.length-2*trim:=by
        have H:0 ≤ (p.length-2*trim)/r:=by
          by_contra! h;have H:m=0:=Nat.floor_of_nonpos h.le
          omega
        exact (le_div_iff₀ hr).mp (Nat.floor_le H)
      unfold CubicParent.length at hLen'
      unfold s t
      exact ⟨by linarith,by linarith [mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) m)],by linarith⟩
    have hSub:p.interval\Icc s t⊆Icc p.lo s ∪ Icc t p.hi:=by
      rintro x ⟨hx,hx'⟩
      by_cases h:x ≤ s
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨by by_contra! h';exact hx' ⟨by linarith,h'.le⟩,hx.2⟩
    apply (measure_mono hSub).trans
    apply (measure_union_le _ _).trans
    rw [Real.volume_Icc,Real.volume_Icc,←ENNReal.ofReal_add (by linarith [hT.1]) (by linarith [hT.2.2])]
    apply ENNReal.ofReal_le_ofReal
    unfold CubicParent.length at hLen
    unfold s t
    linarith [hLen]
  · have hm0:m=0:=by omega
    have hLen':p.hi-p.lo ≤ 2*trim+r:=by
      change p.length ≤ 2*trim+r*((m:ℝ)+1) at hLen
      rw [hm0,Nat.cast_zero,zero_add,mul_one] at hLen
      exact hLen
    exact (measure_mono Set.diff_subset).trans (by rw [CubicParent.interval,Real.volume_Icc];exact ENNReal.ofReal_le_ofReal hLen')

theorem cubicTileFamily_lost_measure {r trim:ℝ}(hr:0<r)(htrim:0 ≤ trim)(P:Finset CubicParent)
    (hP:∀p ∈ P,p.lo ≤ p.hi):
    (volume:Measure ℝ) (cubicParentUnion P \ cubicPacketUnion r trim (cubicTileFamily r trim P)) ≤
      ENNReal.ofReal ((P.card:ℝ)*(2*trim+r)):=by
  have hSub:cubicParentUnion P\cubicPacketUnion r trim (cubicTileFamily r trim P)⊆
      ⋃p∈P,p.interval\cubicPacketUnion r trim (cubicTileParent r trim p):=by
    rintro x ⟨hx,hx'⟩
    obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨p,hp,hxp,?_⟩
    intro h
    obtain ⟨i,hi,hxi⟩:=Set.mem_iUnion₂.mp h
    exact hx' (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_biUnion.mpr ⟨p,hp,hi⟩,hxi⟩)
  apply (measure_mono hSub).trans
  apply (measure_biUnion_finset_le P _).trans
  calc
    _ ≤ ∑p∈P,ENNReal.ofReal (2*trim+r):=Finset.sum_le_sum (fun p hp=>cubicParent_lost_measure hr htrim p (hP p hp))
    _=_:=by simp [ENNReal.ofReal_mul (Nat.cast_nonneg _),nsmul_eq_mul]

end
end R532
