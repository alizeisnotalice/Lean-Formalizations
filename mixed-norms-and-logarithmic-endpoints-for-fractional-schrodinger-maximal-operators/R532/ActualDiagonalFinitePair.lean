module
public import R532.ActualDiagonalCellPair
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def diagonalFiniteOutput (α p:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(n:ℕ)(g:ℕ→LinePacket)(x:ℝ):ℂ:=
  ∑j∈Finset.range n,((2^j:ℝ)^(-α/(2*p)):ℝ)•fractionalAnnularPhysical α (2^j) T χ (g j) x

theorem diagonalFiniteOutput_measurable (α p:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(n:ℕ)(g:ℕ→LinePacket):
    Measurable (diagonalFiniteOutput α p T χ n g):=by
  unfold diagonalFiniteOutput
  apply Finset.measurable_sum
  intro j hj
  have H:Measurable (((2^j:ℝ)^(-α/(2*p)):ℝ)•fractionalAnnularPhysical α (2^j) T χ (g j)):=
    (fractionalPhysical_measurable α (2^j) (by positivity) T hT χ hχ (g j)).const_smul _
  exact H

theorem diagonalFinitePair_bound {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃D≥0,∀(I:Finset ℤ)(E:ℤ→Set ℝ)(hE:∀i,MeasurableSet (E i))(hEV:∀i,volume (E i)≠⊤),
      ((I:Set ℤ).PairwiseDisjoint E)→
      ∀(T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(K n:ℕ),(∀i,E i⊆Ico (-(K:ℝ)) K)→
      ∀(h:ℤ→ℝ→ℂ)(hh:∀i,Measurable (h i))(hV:∀i x,‖h i x‖≤1)(g:ℕ→LinePacket),
      ‖∑i∈I,(2^(i:ℝ):ℝ)•(∫x in E i,conj (h i x)*diagonalFiniteOutput α p T χ n g x)‖≤
      D*(∑i∈I,(2^(i:ℝ):ℝ)^r*volume.real (E i))^(1/r)*
        (∑j∈Finset.range n,∫x,‖g j x‖^p)^(1/p):=by
  obtain ⟨D,hD,hGlobal⟩:=diagonalPhysical_levels_global hα hα1 hp hp3 hpr hBroad χ hχ hs
  obtain ⟨B,hB,hχB⟩:=actualAnnulusCutoff_bounded χ hχ.continuous hs
  have hr:=hpr.symm.pos
  have hp0:=hpr.pos
  refine ⟨D^(1/r),by positivity,?_⟩
  intro I E hE hEV hDisj T hT hTb K n hWindow h hh hV g
  let U:=fun i (ji:(Σ _j:ℕ,ℤ))=>diagonalPhysicalCellAdjoint α p (E i) (hE i) (hEV i) T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 (h i) (hh i) (hV i)
  let V:=fun ji=>∑i∈I,(2^(i:ℝ):ℝ)•U i ji
  let W:=fun j=>∑k∈diagonalDyadicIndices K (diagonalSpatialDepth α j),V ⟨j,k⟩
  obtain ⟨hFin,hSum⟩:=hGlobal I E hE hEV hDisj T hT hTb B hB hχB K n h hh hV
  let z:=fun j=>(eLpNorm' (W j:ℝ→ℂ) r volume).toReal
  let w:=fun j=>(eLpNorm' (g j:ℝ→ℂ) p volume).toReal
  have hZ:∀j,MemLp (W j:ℝ→ℂ) (ENNReal.ofReal r) volume:=by
    intro j
    apply (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hr)).2
    rw[actualNorm_finite volume (Lp.aestronglyMeasurable _) hr]
    exact lt_top_iff_ne_top.mpr (hFin j)
  have hW:∀j,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal p) volume:=fun j=>(g j).memLp (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.mpr hp0) volume
  have hPair:∀j,⟪W j,(g j).toLp 2⟫_ℂ=
    ∑i∈I,(2^(i:ℝ):ℝ)•((2^j:ℝ)^(-α/(2*p)):ℝ)•(∫x in E i,conj (h i x)*fractionalAnnularPhysical α (2^j) T χ (g j) x):=by
    intro j
    unfold W V
    rw[sum_inner]
    simp_rw[sum_inner,inner_smul_left_eq_smul]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw[←Finset.smul_sum]
    congr 1
    exact diagonalPhysicalCell_pair_sum α p (E i) (hE i) (hEV i) T hT χ hχ.continuous.measurable hs B hB hχB K j (hWindow i) (h i) (hh i) (hV i) (g j)
  have hEq:(∑i∈I,(2^(i:ℝ):ℝ)•(∫x in E i,conj (h i x)*diagonalFiniteOutput α p T χ n g x))=
      ∑j∈Finset.range n,⟪W j,(g j).toLp 2⟫_ℂ:=by
    simp_rw[hPair]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw[←Finset.smul_sum]
    congr 1
    unfold diagonalFiniteOutput
    simp_rw[Finset.mul_sum]
    have hInt:∀j∈Finset.range n,Integrable (fun x=>conj (h i x)*(((2^j:ℝ)^(-α/(2*p)):ℝ)•
      fractionalAnnularPhysical α (2^j) T χ (g j) x)) (volume.restrict (E i)):=by
      intro j hj
      have H:=fractionalPhysical_integrableOn (hEV i) α (2^j) (by positivity) T hT χ hχ.continuous.measurable (g j) B hB hχB
      have H':IntegrableOn (fun x=>conj (h i x)*fractionalAnnularPhysical α (2^j) T χ (g j) x) (E i):=by
        apply H.mono' ((Complex.continuous_conj.measurable.comp (hh i)).mul (fractionalPhysical_measurable α (2^j) (by positivity) T hT χ hχ.continuous.measurable (g j))).aestronglyMeasurable
        exact ae_of_all _ fun x=>by
          change ‖conj (h i x)*fractionalAnnularPhysical α (2^j) T χ (g j) x‖≤_
          rw[norm_mul,Complex.norm_conj];exact mul_le_of_le_one_left (norm_nonneg _) (hV i x)
      have HH:Integrable ((((2^j:ℝ)^(-α/(2*p)):ℝ))•(fun x=>conj (h i x)*fractionalAnnularPhysical α (2^j) T χ (g j) x)) (volume.restrict (E i)):=H'.smul _
      convert HH using 1
      funext x
      simp[Complex.real_smul];ring
    rw[integral_finsetSum _ hInt]
    apply Finset.sum_congr rfl
    intro j hj
    rw[←integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by simp[Complex.real_smul];ring
  rw[hEq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑j∈Finset.range n,z j*w j:=by
      apply Finset.sum_le_sum
      intro j hj
      have hG:MemLp ((g j).toLp 2:ActualL2) (ENNReal.ofReal p) volume:=
        (memLp_congr_ae (SchwartzMap.coeFn_toLp (g j) (by norm_num) volume)).mpr (hW j)
      have H:=actualL2_holder hpr.symm (W j) ((g j).toLp 2) (hZ j) hG
      rw[eLpNorm'_congr_ae (SchwartzMap.coeFn_toLp (g j) (by norm_num) volume)] at H
      exact H
    _≤(∑j∈Finset.range n,z j^r)^(1/r)*(∑j∈Finset.range n,w j^p)^(1/p):=
      Real.inner_le_Lp_mul_Lq_of_nonneg _ hpr.symm (fun _ _=>ENNReal.toReal_nonneg) (fun _ _=>ENNReal.toReal_nonneg)
    _≤_:=by
      have H:=Real.rpow_le_rpow (Finset.sum_nonneg fun _ _=>Real.rpow_nonneg ENNReal.toReal_nonneg _) hSum (one_div_nonneg.mpr hr.le)
      rw[Real.mul_rpow hD (by positivity)] at H
      have hWeq:∀j,w j^p=(∫x,‖g j x‖^p):=by
        intro j
        unfold w
        rw[actualNorm_toReal_integral volume (hW j).aestronglyMeasurable hp0,←Real.rpow_mul
          (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _),one_div_mul_cancel hp0.ne',Real.rpow_one]
      simp_rw[hWeq]
      exact mul_le_mul_of_nonneg_right H (by positivity : 0≤(∑j∈Finset.range n,∫x,‖g j x‖^p)^(1/p))
end
end R532
