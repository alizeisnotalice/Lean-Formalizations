module
public import R532.ActualCFJLZTubeGrouping
public import R532.ActualCFJLZFreePiecesMultiplier

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem cfjlzPartition_square_sum (T:BetaFrequencyTree)(ξ:ℝ):
    ∑i∈T.freqKeys,cfjlzPartition (T.H*(ξ-T.freq i))^2≤1:=by
  have hEq:T.freqKeys.filter (fun i=>T.freq i∈T.nodeInterval (T.depth,0))=T.freqKeys:=by
    apply Finset.filter_true_of_mem
    intro i hi
    rw [T.root_interval]
    exact ((T.freq_range_exact (T.freq i)).mp ⟨i,hi,rfl⟩).1
  calc
    _≤∑i∈T.freqKeys,cfjlzPartition (T.H*(ξ-T.freq i)):=Finset.sum_le_sum (fun i _=>by
      have H:=mul_le_mul_of_nonneg_left (cfjlzPartition_le_one (T.H*(ξ-T.freq i))) (cfjlzPartition_nonneg (T.H*(ξ-T.freq i)))
      simpa [pow_two] using H)
    _=treePartitionMultiplier T (T.depth,0) ξ:=by unfold treePartitionMultiplier;rw [hEq]
    _≤1:=(treePartitionMultiplier_range T _ T.root_valid ξ).2

theorem cfjlzTube_total_mass (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(W:ℝ)(hW:0<W):
    ∑i∈T.freqKeys,∑'l:ℤ,cfjlzTubeMass T h W i l≤(1/4)*(∫ξ,‖h ξ‖^2):=by
  have hEq:∀i,(∑'l:ℤ,cfjlzTubeMass T h W i l)=
      (1/4)*(∫ξ,‖(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ‖^2):=
    fun i=>(cfjlzTubeMass_hasSum T h hh hLp W hW i).tsum_eq
  have hi:Integrable (fun ξ=>‖h ξ‖^2):=hLp.integrable_norm_pow (by decide:2≠0)
  simp_rw [hEq]
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f:=fun i ξ=>‖(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ‖^2
  have hfi:∀i,Integrable (f i):=by
    intro i
    have hM:Measurable (fun ξ=> (cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ):=
      (Complex.continuous_ofReal.measurable.comp (cfjlzPartition_smooth.continuous.measurable.comp
        (measurable_const.mul (measurable_id.sub measurable_const)))).mul hh
    apply hi.mono' (hM.aestronglyMeasurable.norm.pow 2)
    apply ae_of_all
    intro ξ
    change ‖f i ξ‖≤_
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul,Complex.norm_real,Real.norm_of_nonneg (cfjlzPartition_nonneg _)]
    apply pow_le_pow_left₀ (mul_nonneg (cfjlzPartition_nonneg _) (norm_nonneg _)) _ 2
    simpa using mul_le_mul_of_nonneg_right (cfjlzPartition_le_one (T.H*(ξ-T.freq i))) (norm_nonneg (h ξ))
  change ∑i∈T.freqKeys,∫ξ,f i ξ≤_
  rw [←integral_finsetSum _ (fun i _=>hfi i)]
  apply integral_mono (integrable_finsetSum _ (fun i _=>hfi i)) hi
  intro ξ
  have he:∀i,f i ξ=cfjlzPartition (T.H*(ξ-T.freq i))^2*‖h ξ‖^2:=by
    intro i
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cfjlzPartition_nonneg _),mul_pow]
  simp_rw [he,←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (cfjlzPartition_square_sum T ξ) (sq_nonneg _)).trans_eq (one_mul _)

theorem cfjlzTube_grouped_series_energy (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(hW:0<W)
    (i:ℕ)(L:Finset ℤ):
    ∫ξ,‖∑l∈L,cfjlzTubeFrequency T h W i l ξ‖^2≤4*∑l∈L,cfjlzTubeMass T h W i l:=by
  let J:=L.biUnion (cfjlzTubeGroup T.H W)
  have hDis:(↑L:Set ℤ).PairwiseDisjoint (cfjlzTubeGroup T.H W):=by
    intro l hl k hk hne
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨u,hu,hun⟩:=cfjlzTubeGroup_unique T.H_pos hW j
    exact hne ((hun l hj).trans (hun k hj').symm)
  let P:=fun s=>∑j∈J,cfjlzTubeCoeff T h i j*cfjlzFourierMode j s
  have he:∀ξ,(∑l∈L,cfjlzTubeFrequency T h W i l ξ)=
      cfjlzTubeCutoff (T.H*(ξ-T.freq i))*P (T.H*(ξ-T.freq i)):=by
    intro ξ
    simp only [cfjlzTubeFrequency,←Finset.mul_sum,P,J,Finset.sum_biUnion hDis]
  let f:=fun s=>‖cfjlzTubeCutoff s*P s‖^2
  have H:(∫ξ,f (T.H*(ξ-T.freq i)))=T.H⁻¹*(∫s,f s):=by
    have HH:=real_affine_frequency_integral (fun ξ=>f (T.H*(ξ-T.freq i))) (T.freq i) T.H_pos
    have he':(fun ξ=>f (T.H*(T.freq i+ξ/T.H-T.freq i)))=f:=by funext ξ;congr 1;field_simp [T.H_pos.ne'];ring
    rw [he',smul_eq_mul] at HH
    rw [HH,←mul_assoc,inv_mul_cancel₀ T.H_pos.ne',one_mul]
  simp_rw [he]
  change (∫ξ,f (T.H*(ξ-T.freq i)))≤_
  rw [H]
  have hFS:Function.support f⊆Ioc (-2:ℝ) 2:=by
    intro s hs
    have hq:cfjlzTubeCutoff s≠0:=fun he=>hs (by simp [f,he])
    have hq':actualLocalCutoff (s/2)≠0:=fun he=>hq (by simp [cfjlzTubeCutoff,localFrequencyCutoff,he])
    have H:=actualLocalCutoff_support hq'
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have hPI:Continuous P:=by
    unfold P
    apply continuous_finsetSum
    intro j hj
    apply continuous_const.mul
    unfold cfjlzFourierMode
    have hC:Continuous (fun s:ℝ=>Real.pi*(j:ℝ)*s/2):=by fun_prop
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hC)).neg)
  have hI:IntegrableOn (fun s=>‖P s‖^2) (Icc (-2:ℝ) 2):=hPI.norm.pow 2 |>.continuousOn.integrableOn_compact isCompact_Icc
  have hIF:IntegrableOn f (Icc (-2:ℝ) 2):=((cfjlzTubeCutoff_smooth.continuous.mul hPI).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hfb:(∫s,f s)≤∫s in (-2:ℝ)..2,‖P s‖^2:=by
    rw [←intervalIntegral.integral_eq_integral_of_support_subset hFS]
    simp only [intervalIntegral.integral_of_le (show (-2:ℝ)≤2 by norm_num)]
    apply setIntegral_mono_on (hIF.mono_set Ioc_subset_Icc_self) (hI.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    intro s hs
    unfold f
    rw [norm_mul]
    apply pow_le_pow_left₀ (by positivity) _ 2
    simpa using mul_le_mul_of_nonneg_right (cfjlzTubeCutoff_norm s) (norm_nonneg (P s))
  have hP:=cfjlz_fourier_polynomial_energy J (cfjlzTubeCoeff T h i)
  change (∫s in (-2:ℝ)..2,‖P s‖^2)=_ at hP
  rw [hP] at hfb
  calc
    _≤T.H⁻¹*(4*∑j∈J,‖cfjlzTubeCoeff T h i j‖^2):=mul_le_mul_of_nonneg_left hfb (inv_nonneg.mpr T.H_pos.le)
    _=_:=by unfold J cfjlzTubeMass;rw [Finset.sum_biUnion hDis,←Finset.mul_sum];ring

end R532.CFJLZSelection
