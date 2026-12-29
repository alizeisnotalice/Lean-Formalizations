module
public import R532.ActualDiagonalEntropyMultiplicity
public import R532.ActualDiagonalTimeKernelQuadratic
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric Finset
open scoped ENNReal NNReal Classical Topology BigOperators
noncomputable section

theorem diagonalDyadicCell_sub_interval (K m:ℕ)(i:ℤ):
    diagonalDyadicCell K m i⊆Ico ((i:ℝ)/(2:ℝ)^m) (((i:ℝ)+1)/(2:ℝ)^m):=by
  intro x hx
  have h:⌊(2:ℝ)^m*x⌋=i:=hx.2
  have hL:=Int.floor_le ((2:ℝ)^m*x)
  have hU:=Int.lt_floor_add_one ((2:ℝ)^m*x)
  rw[h] at hL hU
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith only[hL]),
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith only[hU])⟩

theorem diagonalDyadicCell_volume (K m:ℕ)(i:ℤ):volume (diagonalDyadicCell K m i)≤ENNReal.ofReal (((2:ℝ)^m)⁻¹):=by
  apply (measure_mono (diagonalDyadicCell_sub_interval K m i)).trans_eq
  rw[Real.volume_Ico,show ((i:ℝ)+1)/(2:ℝ)^m-(i:ℝ)/(2:ℝ)^m=((2:ℝ)^m)⁻¹ by ring]
theorem diagonalDyadicCell_finite (K m:ℕ)(i:ℤ):volume (diagonalDyadicCell K m i)≠⊤:=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (diagonalDyadicCell_volume K m i)
theorem diagonalDyadicCell_diam (K m:ℕ)(i:ℤ):∀y∈diagonalDyadicCell K m i,∀z∈diagonalDyadicCell K m i,
    |z-y|≤((2:ℝ)^m)⁻¹:=by
  intro y hy z hz
  have H:=diagonalDyadicCell_sub_interval K m i hy
  have H':=diagonalDyadicCell_sub_interval K m i hz
  have hI:((i:ℝ)+1)/(2:ℝ)^m-(i:ℝ)/(2:ℝ)^m=((2:ℝ)^m)⁻¹:=by ring
  rw[←hI]
  exact abs_le.mpr ⟨by linarith[H.1,H.2,H'.1,H'.2],by linarith[H.1,H.2,H'.1,H'.2]⟩

theorem diagonalEntropyExceptional_measurable {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)
    {ι κ:Type*}(P:Finset ι)(C:ι→Set Ω)(I:Finset κ)(D:κ→Set Ω)(Q:Set Ω)
    (hC:∀i∈P,MeasurableSet (C i))(hD:∀k∈I,MeasurableSet (D k)):
    MeasurableSet (diagonalEntropyExceptional ν P C I D Q):=by
  unfold diagonalEntropyExceptional
  apply MeasurableSet.biUnion P.countable_toSet
  intro i hi
  apply MeasurableSet.biUnion I.countable_toSet
  intro k hk
  split
  · exact (hC i hi).inter (hD k hk)
  · exact MeasurableSet.empty

def diagonalGoodTimeSet (ν:Measure ℝ)(K m k d:ℕ)(i b:ℤ)(T:ℝ→ℝ):Set ℝ:=
    (diagonalDyadicCell K m i\diagonalEntropyExceptional ν (diagonalDyadicChildren K m k i)
      (diagonalDyadicCell K (m+k)) (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) (diagonalDyadicCell K m i))∩diagonalTimeCell T d b

theorem diagonalGoodTimeSet_measurable (ν:Measure ℝ)(K m k d:ℕ)(i b:ℤ)(T:ℝ→ℝ)(hT:Measurable T):
    MeasurableSet (diagonalGoodTimeSet ν K m k d i b T):=by
  unfold diagonalGoodTimeSet
  exact ((diagonalDyadicCell_measurable K m i).diff
    (diagonalEntropyExceptional_measurable ν _ _ _ _ _ (fun j _=>diagonalDyadicCell_measurable K (m+k) j)
      (fun j _=>diagonalTimeCell_measurable T hT d j))).inter (diagonalTimeCell_measurable T hT d b)

def diagonalGoodTimeAmplitude (E:Set ℝ)(K m k d:ℕ)(i b:ℤ)(T:ℝ→ℝ)(v:ℝ→ℂ):ℝ→ℝ:=
    (E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T).indicator (fun x=>‖v x‖)

theorem diagonalGoodTimeAmplitude_measurable (E:Set ℝ)(hE:MeasurableSet E)(K m k d:ℕ)
    (i b:ℤ)(T:ℝ→ℝ)(hT:Measurable T)(v:ℝ→ℂ)(hv:Measurable v):
    Measurable (diagonalGoodTimeAmplitude E K m k d i b T v):=
  hv.norm.indicator (hE.inter (diagonalGoodTimeSet_measurable _ K m k d i b T hT))

theorem diagonalGoodTimeAmplitude_mass (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (K m k d:ℕ)(i b:ℤ)(hb:b∈diagonalDyadicIndices 1 d)(T:ℝ→ℝ)(hT:Measurable T)
    (v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1)
    (j:ℤ)(hj:j∈diagonalDyadicChildren K m k i):
    (∫x in diagonalDyadicCell K (m+k) j,diagonalGoodTimeAmplitude E K m k d i b T v x)≤
      (2*diagonalConditional (volume.restrict E) (diagonalDyadicCell K m i) (diagonalTimeCell T d b))*
        volume.real (diagonalDyadicCell K (m+k) j):=by
  let ν:=volume.restrict E
  have : IsFiniteMeasure ν:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
  let Q:=diagonalDyadicCell K m i
  let P:=diagonalDyadicCell K (m+k) j
  let D:=diagonalTimeCell T d b
  let S:=diagonalGoodTimeSet ν K m k d i b T
  let g:=diagonalGoodTimeAmplitude E K m k d i b T v
  let q:=diagonalConditional ν Q D
  have hq:0≤q:=diagonalConditional_nonneg ν Q D
  have hG:Measurable g:=diagonalGoodTimeAmplitude_measurable E hE K m k d i b T hT v hv
  have hG0:∀x,0≤g x:=fun x=>Set.indicator_nonneg (fun _ _=>norm_nonneg _) x
  have hG1:∀x,g x≤1:=fun x=>by
    change (E∩S).indicator (fun x=>‖v x‖) x≤1
    by_cases h:x∈E∩S <;> simp[h,hV x]
  have hP:MeasurableSet P:=diagonalDyadicCell_measurable K (m+k) j
  have hD:MeasurableSet D:=diagonalTimeCell_measurable T hT d b
  have hS:MeasurableSet S:=diagonalGoodTimeSet_measurable ν K m k d i b T hT
  have : IsFiniteMeasure (volume.restrict P):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr (diagonalDyadicCell_finite K (m+k) j)⟩
  have hI:IntegrableOn g P:=(integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (hG0 x)];exact hG1 x)
  change (∫x in P,g x)≤2*q*volume.real P
  by_cases H:2*q<diagonalConditional ν P D
  · have hZero:∀x∈P,g x=0:=by
      intro x hx
      apply Set.indicator_of_notMem
      intro hx'
      have hxS:x∈S:=hx'.2
      have hxD:x∈D:=hxS.2
      have hE':x∈diagonalEntropyExceptional ν (diagonalDyadicChildren K m k i)
          (diagonalDyadicCell K (m+k)) (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) Q:=by
        unfold diagonalEntropyExceptional
        apply mem_iUnion₂.mpr
        refine ⟨j,hj,mem_iUnion₂.mpr ⟨b,hb,?_⟩⟩
        rw[ite_eq_left H]
        exact ⟨hx,hxD⟩
      exact hxS.1.2 hE'
    rw[setIntegral_congr_fun hP hZero,integral_zero]
    positivity
  · have hBound:∀x∈P,g x≤(E∩D).indicator (fun _=>1) x:=by
      intro x hx
      by_cases h:x∈E∩S
      · have h':x∈E∩D:=⟨h.1,h.2.2⟩
        rw[indicator_of_mem h'];exact hG1 x
      · rw[show g x=0 from indicator_of_notMem h _]
        exact indicator_nonneg (fun _ _=>zero_le_one) _
    have hId:IntegrableOn ((E∩D).indicator (fun _=> (1:ℝ))) P:=(integrable_const (1:ℝ)).indicator (hE.inter hD)
    have HH:=setIntegral_mono_on hI hId hP hBound
    rw[integral_indicator (hE.inter hD),Measure.restrict_restrict (hE.inter hD),setIntegral_const,smul_eq_mul,mul_one] at HH
    have he:(volume.real ((E∩D)∩P))=ν.real (P∩D):=by
      unfold Measure.real ν
      rw[Measure.restrict_apply (hP.inter hD)]
      rw[show (E∩D)∩P=(P∩D)∩E by ext x;simp[and_left_comm,and_comm,and_assoc]]
    rw[he] at HH
    apply HH.trans
    rw[←diagonalConditional_mass ν P D]
    calc
      _≤ν.real P*(2*q):=mul_le_mul_of_nonneg_left (le_of_not_gt H) measureReal_nonneg
      _≤volume.real P*(2*q):=mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (diagonalDyadicCell_finite K (m+k) j) (Measure.restrict_le_self (μ:=volume) P)) (by positivity)
      _=_:=by ring
end
end R532
