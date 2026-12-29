module
public import R532.ActualDiagonalFarYoung
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def diagonalLevelFunction (I:Finset ℤ)(E:ℤ→Set ℝ)(h:ℤ→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑i∈I,(2^(i:ℝ):ℝ)•(E i).indicator (h i) x

theorem diagonalLevelFunction_measurable (I:Finset ℤ)(E:ℤ→Set ℝ)(hE:∀i,MeasurableSet (E i))(h:ℤ→ℝ→ℂ)(hh:∀i,Measurable (h i)):
    Measurable (diagonalLevelFunction I E h):=by
  unfold diagonalLevelFunction
  apply Finset.measurable_sum
  intro i hi
  have H:Measurable ((2^(i:ℝ):ℝ)•(E i).indicator (h i)):=((hh i).indicator (hE i)).const_smul _
  exact H

theorem diagonalAdjointKernel_bounded {α N:ℝ}(hN:0<N)(T:ℝ→ℝ)(χ:ℝ→ℂ)
    (hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(x y:ℝ):
    ‖diagonalAdjointKernel α N T χ x y‖≤B*volume.real (Icc (-2*N) (2*N)):=by
  let F:=Icc (-2*N) (2*N)
  unfold diagonalAdjointKernel
  have hOff:∀ξ∉F,linePhase ξ y*starRingEnd ℂ (diagonalPhysicalK α N T χ univ x ξ)=0:=by
    intro ξ hx
    rw[diagonalPhysicalK_offF hN α T χ hs univ ξ hx x,map_zero,mul_zero]
  rw[←ActualCrossingFiniteKernel.integral_restrict_eq F measurableSet_Icc _ hOff]
  let μ:=volume.restrict F
  have :IsFiniteMeasure μ:=⟨by rw[Measure.restrict_apply_univ];exact measure_Icc_lt_top⟩
  have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun ξ=>linePhase ξ y*starRingEnd ℂ (diagonalPhysicalK α N T χ univ x ξ))
    (ae_of_all _ fun ξ=>by rw[norm_mul,linePhase_norm,one_mul,Complex.norm_conj];exact diagonalPhysicalK_bound α N T χ univ hB hχB x ξ)
  rw[show μ.real univ=volume.real F by unfold μ Measure.real;rw[Measure.restrict_apply_univ]] at H
  exact H

theorem diagonalPhysicalCellAdjoint_integral (α p:ℝ)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(K j:ℕ)(i:ℤ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1):
    (diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ hs B hB hχB K j i h hh hV:ℝ→ℂ)=ᵐ[volume]
      fun y=>(2^(j:ℕ):ℝ)^(-α/(2*p))•∫x in diagonalDyadicCell K (diagonalSpatialDepth α j) i,
        diagonalAdjointKernel α (2^j) T χ x y*((E.indicator h) x):=by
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
  change ((N^(-α/(2*p)):ℝ)•D.physicalOperator.adjoint u:ActualL2)=ᵐ[volume] _
  filter_upwards[Lp.coeFn_smul (N^(-α/(2*p)):ℝ) (D.physicalOperator.adjoint u),
    diagonalPhysical_adjoint_integral hN E hE hEV T hT χ hχ hs B hB hχB S hS hSV (S.indicator h) hh₀] with y hy hA
  change _=_
  rw[hy,Pi.smul_apply,hA]
  congr 1
  change (∫x in S∩E,diagonalAdjointKernel α N T χ x y*S.indicator h x)=_
  have he:S∩E=S:=inter_eq_left.mpr inter_subset_left
  rw[he,←integral_indicator hS,←integral_indicator hQ]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change S.indicator (fun x=>diagonalAdjointKernel α N T χ x y*S.indicator h x) x=Q.indicator (fun x=>diagonalAdjointKernel α N T χ x y*E.indicator h x) x
    by_cases hx:x∈Q <;> by_cases he:x∈E <;> simp[S,hx,he]

theorem diagonalPhysicalLevelsAdjoint_integral (α p:ℝ)(I:Finset ℤ)(E:ℤ→Set ℝ)(hE:∀i,MeasurableSet (E i))(hEV:∀i,volume (E i)≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(K j:ℕ)(i:ℤ)(h:ℤ→ℝ→ℂ)(hh:∀i,Measurable (h i))(hV:∀i x,‖h i x‖≤1):
    let U:=fun b=>diagonalPhysicalCellAdjoint α p (E b) (hE b) (hEV b) T hT χ hχ hs B hB hχB K j i (h b) (hh b) (hV b)
    let V:=∑b∈I,(2^(b:ℝ):ℝ)•U b
    (V:ℝ→ℂ)=ᵐ[volume]fun y=>(2^j:ℝ)^(-α/(2*p))•∫x in diagonalDyadicCell K (diagonalSpatialDepth α j) i,
      diagonalAdjointKernel α (2^j) T χ x y*diagonalLevelFunction I E h x:=by
  dsimp only
  let U:=fun b=>diagonalPhysicalCellAdjoint α p (E b) (hE b) (hEV b) T hT χ hχ hs B hB hχB K j i (h b) (hh b) (hV b)
  let N:ℝ:=2^j
  let Q:=diagonalDyadicCell K (diagonalSpatialDepth α j) i
  let s:=N^(-α/(2*p))
  have hN:0<N:=by dsimp[N];positivity
  have hQ:=diagonalDyadicCell_measurable K (diagonalSpatialDepth α j) i
  have hQV:=diagonalDyadicCell_finite K (diagonalSpatialDepth α j) i
  have :IsFiniteMeasure (volume.restrict Q):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hQV⟩
  have H:∀ᵐ y∂(volume:Measure ℝ),∀b∈I,(U b:ℝ→ℂ) y=s•∫x in Q,diagonalAdjointKernel α N T χ x y*((E b).indicator (h b) x):=
    (ae_ball_iff I.countable_toSet).mpr (fun b _=>diagonalPhysicalCellAdjoint_integral α p (E b) (hE b) (hEV b) T hT χ hχ hs B hB hχB K j i (h b) (hh b) (hV b))
  have HS:∀ᵐ y∂(volume:Measure ℝ),∀b∈I,((2^(b:ℝ):ℝ)•U b:ActualL2) y=(2^(b:ℝ):ℝ)•(U b:ℝ→ℂ) y:=
    (ae_ball_iff I.countable_toSet).mpr (fun b _=>Lp.coeFn_smul _ _)
  filter_upwards[Lp.coeFn_finsetSum I (fun b=>(2^(b:ℝ):ℝ)•U b),H,HS] with y hy hU hS
  rw[hy,Finset.sum_apply,Finset.sum_congr rfl (fun b hb=>hS b hb),Finset.sum_congr rfl (fun b hb=>by rw[hU b hb])]
  simp_rw[smul_comm (2^(_ :ℝ):ℝ) s]
  rw[←Finset.smul_sum]
  congr 1
  have hK:Measurable (fun x=>diagonalAdjointKernel α N T χ x y):=
    (diagonalAdjointKernel_measurable α N T hT χ hχ).comp (measurable_id.prodMk measurable_const)
  have hInt:∀b∈I,Integrable (fun x=>diagonalAdjointKernel α N T χ x y*((E b).indicator (h b) x)) (volume.restrict Q):=by
    intro b hb
    apply actualFinite_integrable _ _ (hK.mul ((hh b).indicator (hE b))) (C:=B*volume.real (Icc (-2*N) (2*N)))
    intro x
    change ‖diagonalAdjointKernel α N T χ x y*((E b).indicator (h b) x)‖≤_
    rw[norm_mul]
    have H:‖(E b).indicator (h b) x‖≤1:=by by_cases hx:x∈E b <;> simp[hx,hV]
    exact (mul_le_of_le_one_right (norm_nonneg _) H).trans (diagonalAdjointKernel_bounded hN T χ hs B hB hχB x y)
  simp_rw[←integral_smul]
  have hInt':∀b∈I,Integrable (fun x=>(2^(b:ℝ):ℝ)•(diagonalAdjointKernel α N T χ x y*((E b).indicator (h b) x))) (volume.restrict Q):=
    fun b hb=>(hInt b hb).smul (2^(b:ℝ):ℝ)
  rw[←integral_finsetSum _ hInt']
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    simp only[Finset.sum_apply,diagonalLevelFunction,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    simp [Complex.real_smul];ring

end
end R532
