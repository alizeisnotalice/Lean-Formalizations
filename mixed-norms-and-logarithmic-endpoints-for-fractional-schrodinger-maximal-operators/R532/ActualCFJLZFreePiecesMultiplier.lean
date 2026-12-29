module
public import R532.ActualCFJLZFreePiecesCount
public import R532.ActualCFJLZBroadMeasure

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem freeFrequencyPieces_partition_multiplier (T:BetaFrequencyTree)(R:Finset FrequencyNode)
    (hR:∀J∈R,T.validNode J)(hDis:(↑R:Set FrequencyNode).PairwiseDisjoint T.nodeInterval)
    (ξ:ℝ):
    ∑I∈freeFrequencyPieces T R,treePartitionMultiplier T I ξ+
      ∑I∈R,treePartitionMultiplier T I ξ=treePartitionMultiplier T (T.depth,0) ξ:=by
  let F:=freeFrequencyPieces T R
  let D:=fun I=>T.freqKeys.filter (fun i=>T.freq i∈T.nodeInterval I)
  have hFdis:Disjoint F R:=by
    apply Finset.disjoint_left.mpr
    intro I hI hR'
    have H:=freeFrequencyPieces_disjoint_record T R hI hR'
    exact Set.disjoint_left.mp H (T.center_mem _ _) (T.center_mem _ _)
  have hPair:(↑(F∪R):Set FrequencyNode).PairwiseDisjoint D:=by
    intro I hi J hj hne
    apply Finset.disjoint_left.mpr
    intro i hI hJ
    have hm:=Finset.mem_filter.mp hI
    have hn:=Finset.mem_filter.mp hJ
    have hI':I∈F∨I∈R:=Finset.mem_union.mp hi
    have hJ':J∈F∨J∈R:=Finset.mem_union.mp hj
    rcases hI' with hIF|hIR <;> rcases hJ' with hJF|hJR
    · exact Set.disjoint_left.mp (freeFrequencyPieces_disjoint T R hIF hJF hne) hm.2 hn.2
    · exact Set.disjoint_left.mp (freeFrequencyPieces_disjoint_record T R hIF hJR) hm.2 hn.2
    · exact Set.disjoint_left.mp (freeFrequencyPieces_disjoint_record T R hJF hIR) hn.2 hm.2
    · exact Set.disjoint_left.mp (hDis hIR hJR hne) hm.2 hn.2
  have hCover:(F∪R).biUnion D=T.freqKeys:=by
    ext i
    constructor
    · intro hi
      obtain ⟨I,hI,hi⟩:=Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hi).1
    · intro hi
      have hx: T.freq i∈Ico (-2:ℝ) 2:=((T.freq_range_exact (T.freq i)).mp ⟨i,hi,rfl⟩).1
      by_cases h:∃I∈R,T.freq i∈T.nodeInterval I
      · obtain ⟨I,hI,hx'⟩:=h
        exact Finset.mem_biUnion.mpr ⟨I,Finset.mem_union_right _ hI,Finset.mem_filter.mpr ⟨hi,hx'⟩⟩
      · obtain ⟨I,hI,hx'⟩:=freeFrequencyPieces_cover T R hR hx (by push_neg at h;exact h)
        exact Finset.mem_biUnion.mpr ⟨I,Finset.mem_union_left _ hI,Finset.mem_filter.mpr ⟨hi,hx'⟩⟩
  have hRoot:D (T.depth,0)=T.freqKeys:=by
    apply Finset.filter_true_of_mem
    intro i hi
    rw [T.root_interval]
    exact ((T.freq_range_exact (T.freq i)).mp ⟨i,hi,rfl⟩).1
  change (∑I∈F,∑i∈D I,cfjlzPartition (T.H*(ξ-T.freq i)))+
    (∑I∈R,∑i∈D I,cfjlzPartition (T.H*(ξ-T.freq i)))=
    ∑i∈D (T.depth,0),cfjlzPartition (T.H*(ξ-T.freq i))
  rw [←Finset.sum_union hFdis,←Finset.sum_biUnion hPair,hCover,hRoot]

theorem treePartitionMultiplier_root_one (T:BetaFrequencyTree){a:ℝ}
    (ha:a≤1)(hH:1≤T.H){ξ:ℝ}(hξ:ξ∈Icc (-a) a):
    treePartitionMultiplier T (T.depth,0) ξ=1:=by
  rw [treePartitionMultiplier_interval T _ T.root_valid]
  have h₁:T.left T.depth 0= -2:=by simp [BetaFrequencyTree.left]
  have h₂:T.right T.depth 0=2:=by norm_num [BetaFrequencyTree.right,BetaFrequencyTree.scale]
  rw [h₁,h₂]
  dsimp only
  have hh:T.H*(ξ-2)≤ -1:=by
    have hh':ξ-2≤ -1:=by linarith [hξ.2]
    exact (mul_le_mul_of_nonneg_left hh' T.H_pos.le).trans (by linarith)
  rw [Real.smoothTransition.one_of_one_le (by nlinarith only [mul_nonneg T.H_pos.le (show 0≤ξ-(-2) by linarith [hξ.1])]),
    Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

/-- Every genuine compactly supported phase density is integrable
after a measurable bounded multiplier. -/
theorem phaseDensity_mul_integrable (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)
    (hh:Measurable h)(hInt:Integrable h)(m:ℝ→ℂ)(hm:Measurable m)
    (D:ℝ)(hD:0≤D)(hb:∀ξ,‖m ξ‖≤D)(z:Plane):
    Integrable (fun ξ=>m ξ*physicalPhaseDensity φ h z ξ):=by
  apply ((hInt.norm.const_mul D).div_const (2*Real.pi)).mono'
    (hm.aestronglyMeasurable.mul ((physicalPhaseDensity_measurable φ h hφ hh).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  apply ae_of_all
  intro ξ
  change ‖m ξ*physicalPhaseDensity φ h z ξ‖≤_
  rw [norm_mul,physicalPhaseDensity_norm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hb ξ) (by positivity)

theorem freeFrequencyPieces_partition_evolution (T:BetaFrequencyTree)(R:Finset FrequencyNode)
    (hR:∀J∈R,T.validNode J)(hDis:(↑R:Set FrequencyNode).PairwiseDisjoint T.nodeInterval)
    (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    {a:ℝ}(ha:1<a)(ha':a<5/4)(hH:2≤T.H)(hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)(z:Plane):
    (∑I∈freeFrequencyPieces T R,actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z)+
      ∑I∈R,actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z=
      actualPhaseEvolution φ h (fun _=>1) z:=by
  have hInt:=compact_frequency_integrable h hLp hSupp
  have hM:∀I,T.validNode I→Integrable (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)*physicalPhaseDensity φ h z ξ):=by
    intro I hI
    apply phaseDensity_mul_integrable φ h hφ hh hInt _ (Complex.continuous_ofReal.measurable.comp (treePartitionMultiplier_smooth T I hI).continuous.measurable) 1 (by norm_num)
    intro ξ
    change ‖(treePartitionMultiplier T I ξ:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (treePartitionMultiplier_range T I hI ξ).1]
    exact (treePartitionMultiplier_range T I hI ξ).2
  unfold actualPhaseEvolution
  rw [←integral_finsetSum _ (fun I hi=>hM I (freeFrequencyPieces_valid T R hi)),←integral_finsetSum _ (fun I hi=>hM I (hR I hi)),
    ←integral_add (integrable_finsetSum _ (fun I hi=>hM I (freeFrequencyPieces_valid T R hi))) (integrable_finsetSum _ (fun I hi=>hM I (hR I hi)))]
  apply integral_congr_ae
  filter_upwards [hSupp] with ξ hx
  simp only [←Finset.sum_mul,←add_mul,←Complex.ofReal_sum,←Complex.ofReal_add,
    freeFrequencyPieces_partition_multiplier T R hR hDis]
  rcases hx with hx|hx
  · have hroot:treePartitionMultiplier T (T.depth,0) ξ=1:=by
      rw [treePartitionMultiplier_interval T _ T.root_valid]
      have h₁:T.left T.depth 0= -2:=by simp [BetaFrequencyTree.left]
      have h₂:T.right T.depth 0=2:=by norm_num [BetaFrequencyTree.right,BetaFrequencyTree.scale]
      rw [h₁,h₂]
      dsimp only
      have hh:T.H*(ξ-2)≤ -1:=by
        have hh':ξ-2≤ -3/4:=by linarith [hx.2]
        have H:=mul_le_mul_of_nonneg_left hh' T.H_pos.le
        linarith only [H,hH]
      rw [Real.smoothTransition.one_of_one_le (by nlinarith only [mul_nonneg T.H_pos.le (show 0≤ξ-(-2) by linarith [hx.1])]),
        Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
    simp [hroot]
  · simp [physicalPhaseDensity,hx]

end R532.CFJLZSelection
