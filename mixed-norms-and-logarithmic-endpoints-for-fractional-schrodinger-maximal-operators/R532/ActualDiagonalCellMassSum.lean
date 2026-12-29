module
public import R532.ActualDiagonalLevelSummation
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section

theorem diagonalCellBad_eq_measure (E:Set ℝ)(hE:MeasurableSet E)(K m d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hT:Measurable T):
    volume.real (diagonalCellBad E K m d i T)=(volume.restrict E).real
      (diagonalEntropyExceptional (volume.restrict E) (diagonalDyadicChildren K m (3*d) i)
      (diagonalDyadicCell K (m+3*d)) (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) (diagonalDyadicCell K m i)):=by
  let X:=diagonalEntropyExceptional (volume.restrict E) (diagonalDyadicChildren K m (3*d) i)
      (diagonalDyadicCell K (m+3*d)) (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) (diagonalDyadicCell K m i)
  have hX:MeasurableSet X:=diagonalEntropyExceptional_measurable (volume.restrict E) _ _ _ _ _
    (fun j _=>diagonalDyadicCell_measurable K (m+3*d) j) (fun b _=>diagonalTimeCell_measurable T hT d b)
  have hSub:X⊆diagonalDyadicCell K m i:=by
    intro x hx
    unfold X diagonalEntropyExceptional at hx
    obtain ⟨j,hj,hx⟩:=mem_iUnion₂.mp hx
    obtain ⟨b,hb,hx⟩:=mem_iUnion₂.mp hx
    split at hx
    next =>
      rw[←diagonalDyadicChildren_cover K m (3*d) i]
      exact mem_iUnion₂.mpr ⟨j,hj,hx.1⟩
    next =>exact False.elim hx
  change volume.real ((E∩diagonalDyadicCell K m i)∩X)=(volume.restrict E).real X
  rw[measureReal_restrict_apply hX]
  congr 1
  ext x
  simp only[mem_inter_iff]
  exact ⟨fun h=>⟨h.2,h.1.1⟩,fun h=>⟨⟨h.2,hSub h.1⟩,h.1⟩⟩

def diagonalCellCost (E:Set ℝ)(T:ℝ→ℝ)(K:ℕ)(α:ℝ)(j d:ℕ)(i:ℤ):ℝ:=
  if (d:ℝ)≤α*j then volume.real (diagonalCellBad E K (diagonalSpatialDepth α j) d i T)
  else volume.real (E∩diagonalDyadicCell K (diagonalSpatialDepth α j) i)

theorem diagonalCellCost_nonneg (E:Set ℝ)(T:ℝ→ℝ)(K:ℕ)(α:ℝ)(j d:ℕ)(i:ℤ):
    0≤diagonalCellCost E T K α j d i:=by unfold diagonalCellCost;split <;> exact measureReal_nonneg

theorem diagonalCellCost_sum (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(hTb:∀x,|T x|≤1){α:ℝ}(hα:0<α)(hα1:α<1):
    ∃C≥0,∀K N d:ℕ,
      (∑j∈Finset.range N,∑i∈diagonalDyadicIndices K (diagonalSpatialDepth α j),diagonalCellCost E T K α j d i)≤
        C*((d:ℝ)+1)^2*volume.real E:=by
  let ν:=volume.restrict E
  have :IsFiniteMeasure ν:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
  have hν:ν.real univ=volume.real E:=by unfold ν Measure.real;rw[Measure.restrict_apply_univ]
  obtain ⟨B,hB,hSum⟩:=diagonalSpatialDepth_sum α hα.le hα1
  let C:=((B:ℝ)*6*Real.log 2)/diagonalEntropyC+1/α+1
  have hEC:=diagonalEntropyC_pos
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro K N d
  let F:=fun j=>diagonalDyadicException ν K (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) (diagonalSpatialDepth α j) (3*d)
  have hF:∀j,0≤F j:=fun j=>Finset.sum_nonneg (fun _ _=>measureReal_nonneg)
  have hPart:∀m,∑i∈diagonalDyadicIndices K m,volume.real (E∩diagonalDyadicCell K m i)≤volume.real E:=by
    intro m
    have H:=diagonal_measureReal_partition ν (diagonalDyadicIndices K m) (diagonalDyadicCell K m)
      (fun i _=>diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_disjoint K m)
    have he:∀i,volume.real (E∩diagonalDyadicCell K m i)=ν.real (diagonalDyadicCell K m i):=by
      intro i
      rw[show E∩diagonalDyadicCell K m i=diagonalDyadicCell K m i∩E by exact inter_comm _ _]
      exact (measureReal_restrict_apply (diagonalDyadicCell_measurable K m i)).symm
    simp_rw[he]
    rw[←H]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq hν
  have hEach:∀j∈Finset.range N,
    (∑i∈diagonalDyadicIndices K (diagonalSpatialDepth α j),diagonalCellCost E T K α j d i)≤
      F j+(if α*j<(d:ℝ) then volume.real E else 0):=by
    intro j hj
    unfold diagonalCellCost
    by_cases h:(d:ℝ)≤α*j
    · simp only[h,if_true,not_lt_of_ge h,if_false,add_zero]
      unfold F diagonalDyadicException
      apply Finset.sum_le_sum
      intro i hi
      exact (diagonalCellBad_eq_measure E hE K (diagonalSpatialDepth α j) d i T hT).le
    · simp only[h,if_false,lt_of_not_ge h,if_true]
      exact (hPart _).trans (by linarith[hF j])
  have hSmall:(((Finset.range N).filter (fun j:ℕ=>α*(j:ℝ)<(d:ℝ))).card:ℝ)≤(d:ℝ)/α+1:=by
    let n:=⌈(d:ℝ)/α⌉₊
    have hn:(d:ℝ)/α≤(n:ℝ):=Nat.le_ceil _
    have hn':(n:ℝ)<(d:ℝ)/α+1:=Nat.ceil_lt_add_one (by positivity)
    have hCard:((Finset.range N).filter (fun j:ℕ=>α*(j:ℝ)<(d:ℝ))).card≤n:=by
      apply (Finset.card_le_card (t:=Finset.range n) ?_).trans_eq (Finset.card_range n)
      intro j hj
      have H:= (Finset.mem_filter.mp hj).2
      have Hj:(j:ℝ)<(d:ℝ)/α:=(lt_div_iff₀ hα).mpr (by nlinarith only[H])
      exact Finset.mem_range.mpr (by exact_mod_cast Hj.trans_le hn)
    exact (show (((Finset.range N).filter (fun j:ℕ=>α*(j:ℝ)<(d:ℝ))).card:ℝ)≤n by exact_mod_cast hCard).trans hn'.le
  have hEnt:=hSum N (fun m=>diagonalDyadicException ν K (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) m (3*d))
    (fun _=>Finset.sum_nonneg (fun _ _=>measureReal_nonneg))
  have hEnt2:=diagonalTimeEntropy_all ν K T hT hTb N d
  have hEnt3:(∑j∈Finset.range N,F j)≤(B:ℝ)*((((3*d:ℕ):ℝ)*(volume.real E*((d+2:ℝ)*Real.log 2)))/diagonalEntropyC):=by
    rw[←hν]
    exact hEnt.trans (mul_le_mul_of_nonneg_left hEnt2 (by positivity))
  refine (Finset.sum_le_sum hEach).trans ?_
  rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine (add_le_add hEnt3 (mul_le_mul_of_nonneg_right hSmall measureReal_nonneg)).trans ?_
  have hd:0≤(d:ℝ):=Nat.cast_nonneg _
  have hD:3*(d:ℝ)*(d+2)≤6*(d+1)^2:=by nlinarith
  have hD':(d:ℝ)/α+1≤(1/α+1)*((d:ℝ)+1)^2:=by
    have H: (d:ℝ)≤(d+1)^2:=by nlinarith
    have H':1≤((d:ℝ)+1)^2:=by nlinarith
    nlinarith only[mul_le_mul_of_nonneg_right H (show 0≤1/α by positivity),H',show (d:ℝ)/α=d*(1/α) by ring]
  push_cast
  unfold C
  have hC₀:0≤(B:ℝ)*Real.log 2/diagonalEntropyC*volume.real E:=by positivity
  have H1:=mul_le_mul_of_nonneg_right hD hC₀
  have H2:=mul_le_mul_of_nonneg_right hD' (show 0≤volume.real E from measureReal_nonneg)
  linarith only[H1,H2,show (B:ℝ)*(3*d*(volume.real E*((d+2)*Real.log 2))/diagonalEntropyC)=3*(d:ℝ)*(d+2)*((B:ℝ)*Real.log 2/diagonalEntropyC*volume.real E) by ring,
    show ((B:ℝ)*6*Real.log 2/diagonalEntropyC+1/α+1)*((d:ℝ)+1)^2*volume.real E=
      6*((d:ℝ)+1)^2*((B:ℝ)*Real.log 2/diagonalEntropyC*volume.real E)+(1/α+1)*((d:ℝ)+1)^2*volume.real E by ring]

end
end R532
