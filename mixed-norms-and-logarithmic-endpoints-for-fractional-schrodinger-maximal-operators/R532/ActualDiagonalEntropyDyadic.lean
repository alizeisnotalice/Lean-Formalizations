module
public import R532.ActualDiagonalEntropyMeasure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

def diagonalDyadicLabel (m:ℕ)(x:ℝ):ℤ:=⌊(2:ℝ)^m*x⌋
def diagonalDyadicIndices (K:ℕ)(m:ℕ):Finset ℤ:=Finset.Icc (-(K:ℤ)*2^m) ((K:ℤ)*2^m)
def diagonalDyadicCell (K m:ℕ)(i:ℤ):Set ℝ:=Ico (-(K:ℝ)) K∩{x|diagonalDyadicLabel m x=i}

theorem diagonalDyadicCell_measurable (K m:ℕ)(i:ℤ):MeasurableSet (diagonalDyadicCell K m i):=
  measurableSet_Ico.inter ((Int.measurable_floor.comp ((measurable_const).mul measurable_id)) (measurableSet_singleton i))
theorem diagonalDyadicCell_disjoint (K m:ℕ):
    (↑(diagonalDyadicIndices K m):Set ℤ).PairwiseDisjoint (diagonalDyadicCell K m):=by
  intro i hi j hj hn
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hn (hx.2.symm.trans hy.2)

theorem diagonalDyadicLabel_mem {K m:ℕ}{x:ℝ}(hx:x∈Ico (-(K:ℝ)) K):
    diagonalDyadicLabel m x∈diagonalDyadicIndices K m:=by
  have hpos:0<(2:ℝ)^m:=by positivity
  have hL:(-(K:ℝ))*(2:ℝ)^m ≤(2:ℝ)^m*x:=by nlinarith only [mul_le_mul_of_nonneg_right hx.1 hpos.le]
  have hU:(2:ℝ)^m*x≤(K:ℝ)*(2:ℝ)^m:=by nlinarith only [mul_le_mul_of_nonneg_left hx.2.le hpos.le]
  have HL:=Int.floor_mono hL
  have HU:=Int.floor_mono hU
  have hL':(-(K:ℝ))*(2:ℝ)^m= (-(K:ℤ)*2^m:ℤ):=by push_cast;ring
  have hU':(K:ℝ)*(2:ℝ)^m=((K:ℤ)*2^m:ℤ):=by push_cast;ring
  rw[hL',Int.floor_intCast] at HL
  rw[hU',Int.floor_intCast] at HU
  exact Finset.mem_Icc.mpr ⟨HL,HU⟩

theorem diagonalDyadicCell_cover (K m:ℕ):
    (⋃i∈diagonalDyadicIndices K m,diagonalDyadicCell K m i)=Ico (-(K:ℝ)) K:=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp hx
    exact hxi.1
  · intro hx
    exact mem_iUnion₂.mpr ⟨diagonalDyadicLabel m x,diagonalDyadicLabel_mem hx,hx,rfl⟩

theorem diagonalDyadicLabel_parent (m k:ℕ)(x:ℝ):
    diagonalDyadicLabel (m+k) x/(2:ℤ)^k=diagonalDyadicLabel m x:=by
  unfold diagonalDyadicLabel
  rw[pow_add,show (2:ℝ)^m*2^k*x=((2:ℝ)^m*x)*2^k by ring]
  have H:=Int.mul_cast_floor_div_cancel_of_pos (R:=ℝ) (n:=(2:ℤ)^k) (by positivity) ((2:ℝ)^m*x)
  push_cast at H
  exact H

def diagonalDyadicChildren (K m k:ℕ)(i:ℤ):Finset ℤ:=
  (diagonalDyadicIndices K (m+k)).filter (fun j=>j/(2:ℤ)^k=i)

theorem diagonalDyadicChildren_cover (K m k:ℕ)(i:ℤ):
    (⋃j∈diagonalDyadicChildren K m k i,diagonalDyadicCell K (m+k) j)=diagonalDyadicCell K m i:=by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,hxx⟩:=mem_iUnion₂.mp hx
    have hP: j/(2:ℤ)^k=i:=(Finset.mem_filter.mp hj).2
    refine ⟨hxx.1,?_⟩
    change diagonalDyadicLabel m x=i
    have hxx':diagonalDyadicLabel (m+k) x=j:=hxx.2
    rw[←diagonalDyadicLabel_parent m k x,hxx',hP]
  · intro hx
    apply mem_iUnion₂.mpr
    refine ⟨diagonalDyadicLabel (m+k) x,Finset.mem_filter.mpr ⟨diagonalDyadicLabel_mem hx.1,?_⟩,hx.1,rfl⟩
    rw[diagonalDyadicLabel_parent m k x,hx.2]

theorem diagonalDyadicChildren_disjoint (K m k:ℕ)(i:ℤ):
    (↑(diagonalDyadicChildren K m k i):Set ℤ).PairwiseDisjoint (diagonalDyadicCell K (m+k)):=by
  intro j hj l hl hne
  exact diagonalDyadicCell_disjoint K (m+k) (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hl).1 hne

end
end R532
