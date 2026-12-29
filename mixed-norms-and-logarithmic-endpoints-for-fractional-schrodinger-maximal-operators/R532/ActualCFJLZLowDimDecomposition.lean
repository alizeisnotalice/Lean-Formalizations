module
public import R532.ActualCFJLZLowDimensionFrequency

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

def cfjlzKeyMultiplier (T:BetaFrequencyTree)(F:Finset ℕ)(ξ:ℝ):ℝ:=
  ∑i∈F,cfjlzPartition (T.H*(ξ-T.freq i))

theorem cfjlzFreeKeys_decomposition (T:BetaFrequencyTree)(D:Finset FrequencyNode)
    (hD:∀I∈D,T.validNode I)(P:FrequencyNode)(ξ:ℝ):
    treePartitionMultiplier T P ξ=
      cfjlzKeyMultiplier T (cfjlzFreeKeys T D P) ξ+
        ∑I∈maximalFrequencyRecords T D,treeIntersectionMultiplier T I P ξ:=by
  let F:=T.freqKeys.filter (fun i=>T.freq i∈T.nodeInterval P)
  let G:=cfjlzFreeKeys T D P
  let R:=maximalFrequencyRecords T D
  let S:=fun I=>T.freqKeys.filter (fun i=>T.freq i∈T.nodeInterval I∩T.nodeInterval P)
  have hG:G⊆F:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩
  have hDis:(↑R:Set FrequencyNode).PairwiseDisjoint S:=by
    have h:=maximalFrequencyRecords_disjoint T D (fun I hi=>(hD I hi).1)
    intro I hI J hJ hne
    exact Finset.disjoint_left.mpr (fun i hi hj=>Set.disjoint_left.mp (h hI hJ hne)
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1)
  have hCover:R.biUnion S=F\G:=by
    ext i
    constructor
    · intro hi
      obtain ⟨I,hI,hi⟩:=Finset.mem_biUnion.mp hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.2⟩,?_⟩
      intro hg
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 I (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hi).2.1
    · intro hi
      have hF:=Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1
      have hNot:= (Finset.mem_sdiff.mp hi).2
      have hEx:∃I∈D,T.freq i∈T.nodeInterval I:=by
        by_contra! H
        exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hF.1,H⟩,hF.2⟩)
      obtain ⟨I,hI,hx⟩:=hEx
      obtain ⟨J,hJ,hA⟩:=maximalFrequencyRecords_cover T D I hI
      exact Finset.mem_biUnion.mpr ⟨J,hJ,Finset.mem_filter.mpr ⟨hF.1,T.ancestor_interval hA (hD J (Finset.mem_filter.mp hJ).1).1 hx,hF.2⟩⟩
  change ∑i∈F,cfjlzPartition (T.H*(ξ-T.freq i))=
    (∑i∈G,cfjlzPartition (T.H*(ξ-T.freq i)))+∑I∈R,∑i∈S I,cfjlzPartition (T.H*(ξ-T.freq i))
  rw [←Finset.sum_biUnion hDis,hCover,add_comm,Finset.sum_sdiff hG]

theorem cfjlzKeyMultiplier_integrable (T:BetaFrequencyTree)(F:Finset ℕ)(φ:ℝ→ℝ)(h:ℝ→ℂ)
    (hφ:Measurable φ)(hh:Measurable h)(hInt:Integrable h)(m:ℝ→ℂ)(hm:Measurable m)
    (B:ℝ)(hB:0≤B)(hb:∀ξ,‖m ξ‖≤B)(z:Plane):
    Integrable (fun ξ=>m ξ*(cfjlzKeyMultiplier T F ξ:ℂ)*physicalPhaseDensity φ h z ξ):=by
  apply phaseDensity_mul_integrable φ h hφ hh hInt _ (hm.mul (Complex.continuous_ofReal.measurable.comp
    (continuous_finsetSum _ (fun i _=>cfjlzPartition_smooth.continuous.comp (by fun_prop))).measurable))
    (B*F.card) (by positivity)
  intro ξ
  have hR:0≤cfjlzKeyMultiplier T F ξ:=Finset.sum_nonneg (fun i _=>cfjlzPartition_nonneg _)
  have hCard:cfjlzKeyMultiplier T F ξ≤F.card:=by
    unfold cfjlzKeyMultiplier
    calc
      _≤∑i∈F,(1:ℝ):=Finset.sum_le_sum (fun i _=>cfjlzPartition_le_one _)
      _=_:=by simp
  change ‖m ξ*(cfjlzKeyMultiplier T F ξ:ℂ)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR]
  exact mul_le_mul (hb ξ) hCard hR hB

theorem cfjlzFreeKeys_decomposition_evolution (T:BetaFrequencyTree)(D:Finset FrequencyNode)
    (hD:∀I∈D,T.validNode I)(P:FrequencyNode)(φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hInt:Integrable h)(m:ℝ→ℂ)(hm:Measurable m)(B:ℝ)(hB:0≤B)(hb:∀ξ,‖m ξ‖≤B)(z:Plane):
    actualPhaseEvolution φ h (fun ξ=>m ξ*(treePartitionMultiplier T P ξ:ℂ)) z=
      actualPhaseEvolution φ h (fun ξ=>m ξ*(cfjlzKeyMultiplier T (cfjlzFreeKeys T D P) ξ:ℂ)) z+
        ∑I∈maximalFrequencyRecords T D,actualPhaseEvolution φ h (fun ξ=>m ξ*(treeIntersectionMultiplier T I P ξ:ℂ)) z:=by
  have hI:∀I,Integrable (fun ξ=>m ξ*(treeIntersectionMultiplier T I P ξ:ℂ)*physicalPhaseDensity φ h z ξ):=by
    intro I
    exact cfjlzKeyMultiplier_integrable T (T.freqKeys.filter (fun i=>T.freq i∈T.nodeInterval I∩T.nodeInterval P)) φ h hφ hh hInt m hm B hB hb z
  unfold actualPhaseEvolution
  rw [←integral_finsetSum _ (fun I _=>hI I),←integral_add
    (cfjlzKeyMultiplier_integrable T _ φ h hφ hh hInt m hm B hB hb z) (integrable_finsetSum _ (fun I _=>hI I))]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp_rw [cfjlzFreeKeys_decomposition T D hD P ξ,Complex.ofReal_add,Complex.ofReal_sum,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]

end R532.CFJLZSelection
