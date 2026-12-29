module
public import R532.ActualDiagonalEntropyFinal
@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

def diagonalTimeCell (T:ℝ→ℝ)(d:ℕ)(i:ℤ):Set ℝ:={x|diagonalDyadicLabel d (T x)=i}
theorem diagonalTimeCell_measurable (T:ℝ→ℝ)(hT:Measurable T)(d:ℕ)(i:ℤ):
    MeasurableSet (diagonalTimeCell T d i):=
  (Int.measurable_floor.comp (measurable_const.mul hT)) (measurableSet_singleton i)

theorem diagonalTimeCell_disjoint (T:ℝ→ℝ)(d:ℕ):
    (↑(diagonalDyadicIndices 1 d):Set ℤ).PairwiseDisjoint (diagonalTimeCell T d):=by
  intro i hi j hj hne
  exact Set.disjoint_left.mpr fun x hx hy=>hne (hx.symm.trans hy)

theorem diagonalTimeCell_cover (T:ℝ→ℝ)(hT:∀x,|T x|≤1)(d:ℕ):
    (⋃i∈diagonalDyadicIndices 1 d,diagonalTimeCell T d i)=univ:=by
  apply Set.eq_univ_of_forall
  intro x
  refine mem_iUnion₂.mpr ⟨diagonalDyadicLabel d (T x),?_,rfl⟩
  have H:=abs_le.mp (hT x)
  rcases lt_or_eq_of_le H.2 with h|h
  · exact diagonalDyadicLabel_mem (K:=1) (m:=d) ⟨by simpa using H.1,by simpa using h⟩
  · rw[h]
    unfold diagonalDyadicLabel diagonalDyadicIndices
    rw[mul_one, show (2:ℝ)^d=((2:ℤ)^d:ℤ) by push_cast; norm_num,Int.floor_intCast]
    apply Finset.mem_Icc.mpr
    constructor
    · norm_num
    · simp

theorem diagonalTimeCell_distance (T:ℝ→ℝ)(d:ℕ)(i:ℤ){x y:ℝ}
    (hx:x∈diagonalTimeCell T d i)(hy:y∈diagonalTimeCell T d i):
    |T x-T y|≤((2:ℝ)^d)⁻¹:=by
  have hd:0<(2:ℝ)^d:=by positivity
  have hx':⌊(2:ℝ)^d*T x⌋=i:=hx
  have hy':⌊(2:ℝ)^d*T y⌋=i:=hy
  have hLx:=Int.floor_le ((2:ℝ)^d*T x)
  have hUx:=Int.lt_floor_add_one ((2:ℝ)^d*T x)
  have hLy:=Int.floor_le ((2:ℝ)^d*T y)
  have hUy:=Int.lt_floor_add_one ((2:ℝ)^d*T y)
  rw[hx'] at hLx hUx
  rw[hy'] at hLy hUy
  apply abs_le.mpr
  constructor
  · rw[←one_div,←neg_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith only[hLx,hUy]
  · rw[←one_div]
    apply (le_div_iff₀ hd).mpr
    nlinarith only[hLy,hUx]
end
end R532
