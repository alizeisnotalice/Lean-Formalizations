module
public import R532.ActualDiagonalLevelPhysicalSum
public import R532.ActualDiagonalFarWeight
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section

def diagonalExpandedCell (L l:ℝ)(i:ℤ):Set ℝ:=Icc (((i:ℝ)-L)*l) (((i:ℝ)+1+L)*l)

theorem diagonalExpandedCell_measurable (L l:ℝ)(i:ℤ):MeasurableSet (diagonalExpandedCell L l i):=measurableSet_Icc

theorem diagonalExpandedCell_far {L:ℝ}(hL:1≤L)(K m:ℕ)(i:ℤ){x y:ℝ}
    (hx:x∈diagonalDyadicCell K m i)(hy:y∉diagonalExpandedCell L (((2:ℝ)^m)⁻¹) i):
    L*((2:ℝ)^m)⁻¹≤|y-x|:=by
  let l:=((2:ℝ)^m)⁻¹
  have hQ:=diagonalDyadicCell_sub_interval K m i hx
  have h1:(i:ℝ)*l≤x:=by simpa only[l,div_eq_mul_inv] using hQ.1
  have h2:x<((i:ℝ)+1)*l:=by simpa only[l,div_eq_mul_inv] using hQ.2
  by_cases hY:y<((i:ℝ)-L)*l
  · have hD:y-x≤ -(L*l):=by nlinarith only[h1,hY]
    have hD':y-x≤0:=hD.trans (neg_nonpos.mpr (by positivity))
    rw[abs_of_nonpos hD']
    linarith
  · have hY':((i:ℝ)+1+L)*l<y:=lt_of_not_ge (fun H=>hy ⟨le_of_not_gt hY,H⟩)
    have hD:L*l≤y-x:=by nlinarith only[h2,hY']
    rw[abs_of_nonneg ((by positivity:L*l≥0).trans hD)]
    exact hD

theorem diagonalExpandedCell_overlap {L:ℝ}(hL:0≤L):
    ∃C:ℕ,1≤C∧∀l>0,∀(I:Finset ℤ)(y:ℝ),((I.filter (fun i=>y∈diagonalExpandedCell L l i)).card≤C):=by
  obtain ⟨C,hC⟩:=exists_nat_gt (L+2)
  refine ⟨2*C+1,by omega,?_⟩
  intro l hl I y
  let k:ℤ:=⌊y/l⌋
  have H:I.filter (fun i=>y∈diagonalExpandedCell L l i)⊆Finset.Icc (k-(C:ℤ)) (k+(C:ℤ)):=by
    intro i hi
    have h:=Finset.mem_filter.mp hi
    have h₁:(i:ℝ)-L≤y/l:=(le_div_iff₀ hl).mpr h.2.1
    have h₂:y/l≤(i:ℝ)+1+L:=(div_le_iff₀ hl).mpr h.2.2
    have hK:=Int.floor_le (y/l)
    have hK':=Int.lt_floor_add_one (y/l)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (k:ℝ)-C≤(i:ℝ) by linarith),by exact_mod_cast (show (i:ℝ)≤(k:ℝ)+C by linarith)⟩
  have HC:=Finset.card_le_card H
  rw[Int.card_Icc] at HC
  have hR:(k+(C:ℤ)+1-(k-(C:ℤ))).toNat=2*C+1:=by omega
  rwa[hR] at HC

theorem diagonalNear_sum_power {L:ℝ}(hL:0≤L){r:ℝ}(hr:1≤r):
    ∃C≥0,∀l>0,∀(I:Finset ℤ)(f:ℤ→ℝ→ℂ)(y:ℝ),
      ‖∑i∈I,(diagonalExpandedCell L l i).indicator (f i) y‖^r≤C*∑i∈I,‖f i y‖^r:=by
  obtain ⟨C,hC,hOverlap⟩:=diagonalExpandedCell_overlap hL
  refine ⟨(C:ℝ)^(r-1),by positivity,?_⟩
  intro l hl I f y
  let J:=I.filter (fun i=>y∈diagonalExpandedCell L l i)
  have hEq:∑i∈I,(diagonalExpandedCell L l i).indicator (f i) y=∑i∈J,f i y:=by
    simp only[Set.indicator_apply,J,Finset.sum_filter]
  rw[hEq]
  have hB:((J.card:ℝ))^(r-1)≤(C:ℝ)^(r-1):=Real.rpow_le_rpow (by positivity) (by exact_mod_cast hOverlap l hl I y) (sub_nonneg.mpr hr)
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) (zero_lt_one.trans_le hr).le).trans ?_
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg J hr (fun i _=>norm_nonneg (f i y))).trans ?_
  apply mul_le_mul hB
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  · positivity
  · positivity

end
end R532
