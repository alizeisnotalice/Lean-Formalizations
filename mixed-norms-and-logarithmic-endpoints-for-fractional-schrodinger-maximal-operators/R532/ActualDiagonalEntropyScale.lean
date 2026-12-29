module
public import R532.ActualDiagonalTimeEntropy
public import Mathlib.Data.Int.Interval
@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

theorem diagonalTimeCard_log (d:ℕ):Real.log (diagonalDyadicIndices 1 d).card≤(d+2:ℝ)*Real.log 2:=by
  have hC:((diagonalDyadicIndices 1 d).card:ℤ)=2*(2:ℤ)^d+1:=by
    unfold diagonalDyadicIndices
    simp only[Nat.cast_one,neg_mul,one_mul]
    rw[Int.card_Icc_of_le (a:=-(2:ℤ)^d) (b:=(2:ℤ)^d) (by
      have H:0≤(2:ℤ)^d:=by positivity
      omega)]
    ring
  have hC':((diagonalDyadicIndices 1 d).card:ℝ)=2*(2:ℝ)^d+1:=by exact_mod_cast hC
  have hpos:0<(2:ℝ)^d:=by positivity
  have hpow:1≤(2:ℝ)^d:=one_le_pow₀ (by norm_num)
  rw[hC']
  have H:=Real.log_le_log (by positivity:0<2*(2:ℝ)^d+1)
    (show 2*(2:ℝ)^d+1≤(2:ℝ)^(d+2) by rw[pow_add];norm_num;nlinarith)
  rw[Real.log_pow] at H
  simpa only[Nat.cast_add,Nat.cast_ofNat] using H

theorem diagonalTimeEntropy_all (ν:Measure ℝ)[IsFiniteMeasure ν](K:ℕ)
    (T:ℝ→ℝ)(hT:Measurable T)(hTb:∀x,|T x|≤1)(N d:ℕ):
    (∑m∈Finset.range N,diagonalDyadicException ν K (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) m (3*d))≤
      (((3*d:ℕ):ℝ)*(ν.real univ*((d+2:ℝ)*Real.log 2)))/diagonalEntropyC:=by
  have H:=diagonalDyadicEntropy_all ν K (diagonalDyadicIndices 1 d) (diagonalTimeCell T d)
    (fun i _=>diagonalTimeCell_measurable T hT d i) (diagonalTimeCell_disjoint T d) (diagonalTimeCell_cover T hTb d) N (3*d)
  exact H.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (diagonalTimeCard_log d) measureReal_nonneg) (by positivity))
    diagonalEntropyC_pos.le)

def diagonalSpatialDepth (α:ℝ)(j:ℕ):ℕ:=⌊(1-α)*(j:ℝ)⌋₊

theorem diagonalSpatialDepth_le (α:ℝ)(hα:0≤α)(_hα1:α≤1)(j:ℕ):diagonalSpatialDepth α j≤j:=by
  unfold diagonalSpatialDepth
  apply Nat.floor_le_of_le
  nlinarith [Nat.cast_nonneg (α:=ℝ) j,mul_nonneg hα (Nat.cast_nonneg (α:=ℝ) j)]

theorem diagonalSpatialDepth_near (α:ℝ)(hα1:α<1)(j j':ℕ)
    (he:diagonalSpatialDepth α j=diagonalSpatialDepth α j'):
    |(j:ℝ)-(j':ℝ)|<1/(1-α):=by
  unfold diagonalSpatialDepth at he
  have hα0:0<1-α:=sub_pos.mpr hα1
  have hL:=Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg (α:=ℝ) j))
  have hU:=Nat.lt_floor_add_one ((1-α)*(j:ℝ))
  have hL':=Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg (α:=ℝ) j'))
  have hU':=Nat.lt_floor_add_one ((1-α)*(j':ℝ))
  rw[he] at hL hU
  apply (lt_div_iff₀ hα0).mpr
  rw[←abs_of_pos hα0,←abs_mul]
  apply abs_lt.mpr
  constructor <;> nlinarith only[hL,hU,hL',hU']
end
end R532
