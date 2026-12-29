module
public import R532.ActualDiagonalPhysicalGoodBin
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators
noncomputable section

def diagonalGoodTimeUnion (E:Set ℝ)(K m k d:ℕ)(i:ℤ)(T:ℝ→ℝ):Set ℝ:=
  E∩(diagonalDyadicCell K m i\diagonalEntropyExceptional (volume.restrict E) (diagonalDyadicChildren K m k i)
      (diagonalDyadicCell K (m+k)) (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) (diagonalDyadicCell K m i))

theorem diagonalGoodTimeUnion_measurable (E:Set ℝ)(hE:MeasurableSet E)(K m k d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hT:Measurable T):
    MeasurableSet (diagonalGoodTimeUnion E K m k d i T):=by
  unfold diagonalGoodTimeUnion
  exact hE.inter ((diagonalDyadicCell_measurable K m i).diff
    (diagonalEntropyExceptional_measurable _ _ _ _ _ _ (fun j _=>diagonalDyadicCell_measurable K (m+k) j)
      (fun j _=>diagonalTimeCell_measurable T hT d j)))

theorem diagonalGoodTimeUnion_supported (E:Set ℝ)(hE:MeasurableSet E)(K m k d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hT:Measurable T)
    (v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1):
    ActualSupportedTest (diagonalDyadicCell K m i) ((diagonalGoodTimeUnion E K m k d i T).indicator v):=by
  refine ⟨hv.indicator (diagonalGoodTimeUnion_measurable E hE K m k d i T hT),?_,?_⟩
  · intro x
    by_cases h:x∈diagonalGoodTimeUnion E K m k d i T <;> simp[h,hV x]
  · intro x hx
    apply indicator_of_notMem
    intro H
    exact hx H.2.1

theorem diagonalGoodTimeTest_inter (E:Set ℝ)(K m k d:ℕ)(i b:ℤ)(T:ℝ→ℝ)(v:ℝ→ℂ):
    diagonalGoodTimeTest E K m k d i b T v=(diagonalTimeCell T d b).indicator ((diagonalGoodTimeUnion E K m k d i T).indicator v):=by
  funext x
  unfold diagonalGoodTimeTest diagonalGoodTimeUnion diagonalGoodTimeSet
  by_cases hD:x∈diagonalTimeCell T d b <;> by_cases hE:x∈E <;>
    by_cases hQ:x∈diagonalDyadicCell K m i <;>
    by_cases hX:x∈diagonalEntropyExceptional (volume.restrict E) (diagonalDyadicChildren K m k i)
      (diagonalDyadicCell K (m+k)) (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) (diagonalDyadicCell K m i) <;>
    simp[hD,hE,hQ,hX]

theorem diagonalGoodTimeTest_sum (E:Set ℝ)(K m k d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hTb:∀x,|T x|≤1)(v:ℝ→ℂ)(x:ℝ):
    ∑b∈diagonalDyadicIndices 1 d,diagonalGoodTimeTest E K m k d i b T v x=
      (diagonalGoodTimeUnion E K m k d i T).indicator v x:=by
  obtain ⟨b,hb,hx⟩:=mem_iUnion₂.mp (show x∈⋃b∈diagonalDyadicIndices 1 d,diagonalTimeCell T d b by
    rw[diagonalTimeCell_cover T hTb];trivial)
  rw[Finset.sum_eq_single_of_mem b hb]
  · rw[diagonalGoodTimeTest_inter,indicator_of_mem hx]
  · intro j hj hne
    rw[diagonalGoodTimeTest_inter,indicator_of_notMem]
    exact fun h=>Set.disjoint_left.mp (diagonalTimeCell_disjoint T d hj hb hne) h hx

theorem diagonalGoodTimeTest_sum_sq (E:Set ℝ)(K m k d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hTb:∀x,|T x|≤1)
    (v:ℝ→ℂ)(hV:∀x,‖v x‖≤1)(x:ℝ):
    ∑b∈diagonalDyadicIndices 1 d,‖diagonalGoodTimeTest E K m k d i b T v x‖^2≤1:=by
  obtain ⟨b,hb,hx⟩:=mem_iUnion₂.mp (show x∈⋃b∈diagonalDyadicIndices 1 d,diagonalTimeCell T d b by
    rw[diagonalTimeCell_cover T hTb];trivial)
  rw[Finset.sum_eq_single_of_mem b hb]
  · rw[diagonalGoodTimeTest_inter,indicator_of_mem hx]
    by_cases H:x∈diagonalGoodTimeUnion E K m k d i T
    · rw[indicator_of_mem H]
      nlinarith only[hV x,norm_nonneg (v x),sq_nonneg (‖v x‖-1),
        mul_nonneg (sub_nonneg.mpr (hV x)) (show 0≤1+‖v x‖ by positivity)]
    · simp[H]
  · intro j hj hne
    rw[diagonalGoodTimeTest_inter,indicator_of_notMem]
    · simp
    · exact fun h=>Set.disjoint_left.mp (diagonalTimeCell_disjoint T d hj hb hne) h hx

theorem diagonalGoodTimeIntegral_sum (E:Set ℝ)(hE:MeasurableSet E)(K m k d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hT:Measurable T)
    (hTb:∀x,|T x|≤1)(v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1):
    ∑b∈diagonalDyadicIndices 1 d,(∫x in diagonalDyadicCell K m i,‖diagonalGoodTimeTest E K m k d i b T v x‖^2)≤((2:ℝ)^m)⁻¹:=by
  let Q:=diagonalDyadicCell K m i
  have hQ:=diagonalDyadicCell_measurable K m i
  have hQV:=diagonalDyadicCell_finite K m i
  have : IsFiniteMeasure (volume.restrict Q):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hQV⟩
  have hI:∀b∈diagonalDyadicIndices 1 d,Integrable (fun x=>‖diagonalGoodTimeTest E K m k d i b T v x‖^2) (volume.restrict Q):=by
    intro b hb
    exact (((actualSupportedTest_memLp (diagonalGoodTimeTest_supported E hE K m k d i b T hT v hv hV) hQ hQV).restrict Q).norm.integrable_sq)
  rw[←integral_finsetSum _ hI]
  refine (integral_mono (integrable_finsetSum _ hI) (integrable_const (1:ℝ))
    (diagonalGoodTimeTest_sum_sq E K m k d i T hTb v hV)).trans ?_
  simp only[integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (diagonalDyadicCell_volume K m i)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem diagonalGoodTimeConditional_sum_le (ν:Measure ℝ)[IsFiniteMeasure ν](K m d:ℕ)(i:ℤ)
    (T:ℝ→ℝ)(hT:Measurable T)(hTb:∀x,|T x|≤1):
    ∑b∈diagonalDyadicIndices 1 d,diagonalConditional ν (diagonalDyadicCell K m i) (diagonalTimeCell T d b)≤1:=by
  by_cases H:0<ν.real (diagonalDyadicCell K m i)
  · exact (diagonalConditional_sum ν _ _ (fun b _=>diagonalTimeCell_measurable T hT d b)
      (diagonalTimeCell_disjoint T d) (diagonalTimeCell_cover T hTb d) _ (diagonalDyadicCell_measurable K m i) H).le
  · have h:ν.real (diagonalDyadicCell K m i)=0:=le_antisymm (le_of_not_gt H) measureReal_nonneg
    simp[diagonalConditional,h]

end
end R532
