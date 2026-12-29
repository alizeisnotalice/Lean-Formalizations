module
public import R532.MixedNecessityPhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def mixedNecessityCenters (m:ℕ)(c r:ℝ)(i:Fin m):ℝ:=c+(i.val:ℝ)*r

def mixedNecessityCells {m:ℕ}(c r a:ℝ):Set ℝ:=
  ⋃i:Fin m,Icc (mixedNecessityCenters m c r i-a) (mixedNecessityCenters m c r i+a)

theorem mixedNecessityCenters_sep (m:ℕ)(c:ℝ){r:ℝ}(hr:0<r):
    ∀ i j:Fin m, i ≠ j → r ≤ |mixedNecessityCenters m c r i-mixedNecessityCenters m c r j|:=by
  intro i j hij
  have hval:i.val≠j.val:=fun h=>hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h|h
  · have h':(i.val:ℝ)+1 ≤ (j.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    unfold mixedNecessityCenters
    have hD:c+(i.val:ℝ)*r-(c+(j.val:ℝ)*r)≤ -r:=by nlinarith
    rw [abs_of_nonpos (by linarith : c+(i.val:ℝ)*r-(c+(j.val:ℝ)*r)≤0)]
    linarith
  · have h':(j.val:ℝ)+1 ≤ (i.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    unfold mixedNecessityCenters
    have hD:r≤c+(i.val:ℝ)*r-(c+(j.val:ℝ)*r):=by nlinarith
    rw [abs_of_nonneg (hr.le.trans hD)]
    exact hD

theorem mixedNecessityCells_measure {m:ℕ}(c:ℝ){r a:ℝ}(hr:0<r)(ha:0≤a)(hsep:2*a<r):
    MeasurableSet (@mixedNecessityCells m c r a) ∧ volume (@mixedNecessityCells m c r a)=ENNReal.ofReal ((m:ℝ)*(2*a)):=by
  unfold mixedNecessityCells
  have hM:∀i:Fin m,MeasurableSet (Icc (mixedNecessityCenters m c r i-a) (mixedNecessityCenters m c r i+a)):=fun _=>measurableSet_Icc
  refine ⟨MeasurableSet.iUnion hM,?_⟩
  have hDis:Pairwise (fun i j:Fin m=>Disjoint (Icc (mixedNecessityCenters m c r i-a) (mixedNecessityCenters m c r i+a))
    (Icc (mixedNecessityCenters m c r j-a) (mixedNecessityCenters m c r j+a))):=by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have H:=mixedNecessityCenters_sep m c hr i j hij
    have hB:|mixedNecessityCenters m c r i-mixedNecessityCenters m c r j|≤2*a:=
      abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
    linarith
  rw [measure_iUnion hDis hM,tsum_fintype]
  simp only [Real.volume_Icc,show ∀y:ℝ,y+a-(y-a)=2*a from fun y=>by ring,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg m)]

theorem mixedNecessityCells_near {m:ℕ}{c r a w:ℝ}(hr:0≤r)(ha:0≤a)(hm:(m:ℝ)*r≤w):
    ∀x∈(@mixedNecessityCells m c r a), |x-c|≤w+a:=by
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  have hi0:0≤(i.val:ℝ):=Nat.cast_nonneg _
  have hiM:(i.val:ℝ)≤m:=by exact_mod_cast i.isLt.le
  have hU: (i.val:ℝ)*r≤w:=(mul_le_mul_of_nonneg_right hiM hr).trans hm
  unfold mixedNecessityCenters at hi
  exact abs_le.mpr ⟨by nlinarith [hi.1,mul_nonneg hi0 hr],by linarith [hi.2]⟩

theorem mixedNecessityCells_hit {m:ℕ}{c r a:ℝ}{h:ℝ→Prop}
    (H:∀x, |x|≤a→h x):
    ∀x∈(@mixedNecessityCells m c r a),∃i:Fin m,h (x-mixedNecessityCenters m c r i):=by
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  refine ⟨i,H _ (abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩)⟩

theorem mixedNecessity_floor_count {w r:ℝ}(hr:0<r)(hw:2*r≤w):
    let m:=⌊w/r⌋₊
    0<m ∧ w/2≤(m:ℝ)*r ∧ (m:ℝ)*r≤w:=by
  let m:=⌊w/r⌋₊
  have hW:2≤w/r:=(le_div_iff₀ hr).2 (by linarith)
  have hUpper:(m:ℝ)≤w/r:=Nat.floor_le (by linarith)
  have hLower:w/r<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have hG:1≤(m:ℝ):=by linarith
  refine ⟨by exact_mod_cast (show (0:ℝ)<(m:ℝ) by linarith),?_,(le_div_iff₀ hr).mp hUpper⟩
  have H:w/r≤2*(m:ℝ):=by linarith
  have H':w≤(2*(m:ℝ))*r:=(div_le_iff₀ hr).mp H
  linarith

end
end R532
