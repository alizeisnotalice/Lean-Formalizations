module
public import R532.ActualDiagonalLevelsGlobal
public import R532.ActualTimeDual
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalPhysicalCell_pair (α p:ℝ)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(K j:ℕ)(i:ℤ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1)(g:SchwartzMap ℝ ℂ):
    ⟪diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ hs B hB hχB K j i h hh hV,g.toLp 2⟫_ℂ=
      ((2^j:ℝ)^(-α/(2*p)):ℝ)•(∫x in E∩diagonalDyadicCell K (diagonalSpatialDepth α j) i,
        conj (h x)*fractionalAnnularPhysical α (2^j) T χ g x):=by
  unfold diagonalPhysicalCellAdjoint
  dsimp only
  rw[inner_smul_left_eq_smul,ContinuousLinearMap.adjoint_inner_left]
  let N:ℝ:=2^j
  have hN:0<N:=by dsimp[N];positivity
  let Q:=diagonalDyadicCell K (diagonalSpatialDepth α j) i
  let S:=E∩Q
  have hQ:=diagonalDyadicCell_measurable K (diagonalSpatialDepth α j) i
  have hS:=hE.inter hQ
  have hSV:volume S≠⊤:=ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)
  let hh₀:=diagonalSupported_indicator S hS h hh hV
  let D:=diagonalPhysicalData hN α T hT χ hχ hs E hE hEV B hB hχB
  let u:=(actualSupportedTest_memLp hh₀ hS hSV).toLp (S.indicator h)
  change (N^(-α/(2*p)):ℝ)•⟪u,D.physicalOperator (g.toLp 2)⟫_ℂ=_
  congr 1
  rw[L2.inner_def,←integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [(actualSupportedTest_memLp hh₀ hS hSV).coeFn_toLp,
    diagonalPhysicalData_schwartz_ae hN α T hT χ hχ hs E hE hEV B hB hχB g] with x hx hy
  rw[hx,hy,RCLike.inner_apply']
  by_cases H:x∈S
  · rw[indicator_of_mem H,indicator_of_mem H.1,indicator_of_mem H]
  · rw[indicator_of_notMem H,map_zero,zero_mul,indicator_of_notMem H]

theorem diagonalPhysicalCell_pair_sum (α p:ℝ)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(K j:ℕ)(hWindow:E⊆Ico (-(K:ℝ)) K)
    (h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1)(g:SchwartzMap ℝ ℂ):
    (∑i∈diagonalDyadicIndices K (diagonalSpatialDepth α j),
      ⟪diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ hs B hB hχB K j i h hh hV,g.toLp 2⟫_ℂ)=
      ((2^j:ℝ)^(-α/(2*p)):ℝ)•(∫x in E,conj (h x)*fractionalAnnularPhysical α (2^j) T χ g x):=by
  simp_rw[diagonalPhysicalCell_pair α p E hE hEV T hT χ hχ hs B hB hχB K j _ h hh hV g]
  rw[←Finset.smul_sum]
  congr 1
  let m:=diagonalSpatialDepth α j
  let I:=diagonalDyadicIndices K m
  let S:=fun i=>E∩diagonalDyadicCell K m i
  let F:=fun x=>conj (h x)*fractionalAnnularPhysical α (2^j) T χ g x
  have he:⋃i∈I,S i=E:=by
    unfold S
    simp_rw[←Set.inter_iUnion]
    rw[diagonalDyadicCell_cover K m,inter_eq_left.mpr hWindow]
  have hDisj:(I:Set ℤ).PairwiseDisjoint S:=by
    intro i hi j hj hne
    exact (diagonalDyadicCell_disjoint K m hi hj hne).mono inter_subset_right inter_subset_right
  have hF:IntegrableOn F E volume:=by
    have H:=fractionalPhysical_integrableOn hEV α (2^j) (by positivity) T hT χ hχ g B hB hχB
    apply H.mono' ((Complex.continuous_conj.measurable.comp hh).mul (fractionalPhysical_measurable α (2^j) (by positivity) T hT χ hχ g)).aestronglyMeasurable
    exact ae_of_all _ fun x=>by
      change ‖conj (h x)*fractionalAnnularPhysical α (2^j) T χ g x‖≤_
      rw[norm_mul,Complex.norm_conj];exact mul_le_of_le_one_left (norm_nonneg _) (hV x)
  have hI:∀i∈I,IntegrableOn F (S i) volume:=fun i _=>hF.mono_set inter_subset_left
  change ∑i∈I,∫x in S i,F x=∫x in E,F x
  rw[←integral_biUnion_finset I (fun i _=>hE.inter (diagonalDyadicCell_measurable K m i)) hDisj hI,he]
end
end R532
