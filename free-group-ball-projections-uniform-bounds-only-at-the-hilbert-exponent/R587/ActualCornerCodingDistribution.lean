module
public import R587.ActualCodingSampleWord
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal CStarAlgebra ComplexOrder
open Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {n k:ℕ}

theorem paperWaveProduct_trace_sq (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ)(t:ℝ):
    (paperCornerTrace n D).realTrace (star (paperWaveProduct (n:=n) D δ α β t)*paperWaveProduct (n:=n) D δ α β t)=1:=by
  let τ:=paperCornerTrace n D
  let F:=actualCornerRadialAlgebra (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹)
  let a:=cornerPaperRadial n D
  let σ:=cornerSigma ((k:ℝ)⁻¹)
  let V:=fun i=>cornerWaveOperator (a i) σ δ (α i) (β i) t
  have hσ:=cornerSigma_nonneg (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  have hσ1:=cornerSigma_lt_one (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  have hMem:∀i<n,V i∈F i:=by
    intro i hi
    have ha:IsSelfAdjoint (a i):=actualCornerRadial_selfadjoint _ _ _ _
    have hR:StarAlgebra.elemental ℂ (a i)≤F i:=by
      unfold StarAlgebra.elemental
      apply StarSubalgebra.topologicalClosure_minimal
      · exact StarAlgebra.adjoin_le (singleton_subset_iff.mpr (actualCornerRadialAlgebra_mem_self _ _ _ _))
      · exact isClosed_closure
    exact hR (cornerWaveOperator_mem_elemental ha hσ hσ1.le hδ (by linarith) _ _ _)
  have hMean:∀i<n,τ.realTrace (V i*star (V i))=1:=by
    intro i hi
    exact cornerWaveOperator_mean τ (actualCornerRadial_selfadjoint _ _ _ _) (actual_paper_corner_spectrum D hi)
      hσ hσ1 hδ hδ1 (actual_paper_corner_continuous_law D hi) _ _ _
  exact (free_variance_actual_moments τ F V n (actual_paper_corner_freePrefix D) hMem hMean).1

def paperFourierPMF (D:SmallRadialProjection k)(X:CornerType (paperProjection n D))
    (hX:(paperCornerTrace n D).realTrace (star X*X)=1):PMF (PaperGroup n k):=
  ⟨fun g=>ENNReal.ofReal ((k:ℝ)*‖groupVNCoeffCLM g (X:PaperVN n k)‖^2),by
    have H:=paperCornerTrace_fourier_mass D X
    rw [hX] at H
    apply (CompleteLattice.summable : Summable (fun g:PaperGroup n k=>ENNReal.ofReal ((k:ℝ)*‖groupVNCoeffCLM g (X:PaperVN n k)‖^2))).hasSum_iff.mpr
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) H.summable,H.tsum_eq]
    simp⟩

theorem paperFourierPMF_apply (D:SmallRadialProjection k)(X:CornerType (paperProjection n D))
    (hX:(paperCornerTrace n D).realTrace (star X*X)=1)(g:PaperGroup n k):
    paperFourierPMF D X hX g=ENNReal.ofReal ((k:ℝ)*‖groupVNCoeffCLM g (X:PaperVN n k)‖^2):=rfl

theorem paperSkeletonLaw_supported (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ){s:CodingSkeleton n}(hs:paperSkeletonLaw D hδ hδ1 α β s≠0):
    ∃m:Fin n→ℕ,codingSkeletonList s∈paperPrefixBlocks m n:=by
  have H:s∈(paperSkeletonLaw D hδ hδ1 α β).support:=hs
  unfold paperSkeletonLaw at H
  rw [PMF.support_map] at H
  obtain ⟨w,hw,hW⟩:=H
  rw [PMF.support_bind] at hw
  obtain ⟨m,hm⟩:=mem_iUnion.mp hw
  obtain ⟨hm,hM⟩:=mem_iUnion.mp hm
  refine ⟨m,?_⟩
  have hE:codingSkeletonList s=w:=by rw [←hW];simp [codingSkeletonList,paperSkeletonOfList]
  rw [hE]
  by_contra h
  apply hM
  rw [paperSignPMF_apply,if_neg h]

theorem paperCodingSample_weight (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(z:CodingSample n)(hz:codingSampleValid z)
    (hS:paperSkeletonLaw D hδ hδ1 α β z.skeleton≠0):
    codingMixture D (paperSkeletonLaw D hδ hδ1 α β) {z}=
      ENNReal.ofReal ((k:ℝ)*‖groupVNCoeffCLM (codingSampleWord (k:=k) z) (paperWaveProduct (n:=n) D δ α β 0:PaperVN n k)‖^2):=by
  obtain ⟨m,hm⟩:=paperSkeletonLaw_supported D hδ hδ1 α β hS
  obtain ⟨C,hC,hW⟩:=actual_gapChoice_from_tuple D z.skeleton.d z.skeleton.letters z.gaps hz
  let w:=codingSkeletonList z.skeleton
  have hw:w∈paperPrefixBlocks m n:=hm
  let a:PaperSignGapIndex (paperPrefixBlocks m n):=⟨⟨w,hw⟩,C⟩
  have hE:paperSignGapWord (k:=k) a=codingSampleWord z:=by
    change FreeGroup.mk (C.pattern (k:=k)).word=FreeGroup.mk (patternOfGaps z.skeleton.d z.skeleton.letters z.gaps).word
    rw [hC]
  rw [codingMixture_singleton,←hE,paperWaveProduct_squared_word_mass D hδ hδ1 α β m a,←hW]
  have hS':(paperSkeletonLaw D hδ hδ1 α β) z.skeleton=
    ENNReal.ofReal (‖paperDegreeScalar δ α β m‖^2*paperDegreeSignMass k m w):=by
    rw [←paperSkeletonOfList_inverse z.skeleton]
    exact paperSkeletonLaw_point D hδ hδ1 α β m hw
  rw [hS',ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (paperDegreeSignMass_nonneg D m w))]
  rfl

/-- The genuine two-stage original law is exactly the squared Fourier
coefficient law of the bounded corner product. In particular neither
the sign weights nor the conditional independent gaps are hypotheses. -/
theorem actual_paper_coding_distribution (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ):
    Measure.map (codingSampleWord (k:=k)) (codingMixture D (paperSkeletonLaw (n:=n) D hδ hδ1 α β))=
      (paperFourierPMF D (paperWaveProduct (n:=n) D δ α β 0) (paperWaveProduct_trace_sq D hδ hδ1 α β 0)).toMeasure:=by
  let wLaw:=paperSkeletonLaw (n:=n) D hδ hδ1 α β
  let μ:=codingMixture D wLaw
  let φ:=codingSampleWord (n:=n) (k:=k)
  let X:=paperWaveProduct (n:=n) D δ α β 0
  let ν:Measure (PaperGroup n k):=(paperFourierPMF D X (paperWaveProduct_trace_sq D hδ hδ1 α β 0)).toMeasure
  haveI:IsProbabilityMeasure μ:=codingMixture_probability D wLaw
  have hφ:Measurable φ:=measurable_of_countable _
  haveI:IsProbabilityMeasure (Measure.map φ μ):=(Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  haveI:IsProbabilityMeasure ν:=by unfold ν;infer_instance
  have hLe:∀g:PaperGroup n k,(Measure.map φ μ) {g}≤ν {g}:=by
    intro g
    by_cases hzero:(Measure.map φ μ) {g}=0
    · rw [hzero];exact zero_le
    have hnonzero:μ (φ ⁻¹' {g})≠0:=by
      rwa [Measure.map_apply hφ (measurableSet_singleton _)] at hzero
    have hEx:∃z:CodingSample n,φ z=g∧μ {z}≠0:=by
      by_contra! H
      apply hnonzero
      rw [←μ.tsum_indicator_apply_singleton (φ ⁻¹' {g}) (hφ (measurableSet_singleton _))]
      apply ENNReal.tsum_eq_zero.mpr
      intro z
      by_cases hz:φ z=g <;> simp [Set.indicator_apply,hz,H z]
    obtain ⟨z,hz,hz₀⟩:=hEx
    have hvalid:codingSampleValid z:=by
      by_contra hn
      have hAE:=codingMixture_valid_ae D wLaw
      rw [ae_iff] at hAE
      exact hz₀ (measure_mono_null (show ({z}:Set (CodingSample n))⊆{x|¬skeletonValid x.skeleton.d x.skeleton.letters x.gaps} from
        fun x hx=>by have h:=mem_singleton_iff.mp hx;subst x;exact hn) hAE)
    have hs:wLaw z.skeleton≠0:=by
      intro he
      apply hz₀
      change codingMixture D wLaw {z}=0
      rw [codingMixture_singleton,he,zero_mul]
    rw [←hz,codingMixture_word_singleton D wLaw z hvalid,paperCodingSample_weight D hδ hδ1 α β z hvalid hs]
    unfold ν
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),paperFourierPMF_apply]
  letI:Countable (PaperGenerator n k):=Function.Injective.countable (f:=fun a=> (a.category,a.payload))
    (fun _ _ h=>payload_category_injective (congrArg Prod.fst h) (congrArg Prod.snd h))
  letI:Countable (PaperGroup n k):=Function.Injective.countable FreeGroup.toWord_injective
  apply Measure.eq_of_le_of_isProbabilityMeasure
  rw [Measure.le_iff]
  intro A hA
  change (Measure.map φ μ) A≤ν A
  rw [←(Measure.map φ μ).tsum_indicator_apply_singleton A hA,←ν.tsum_indicator_apply_singleton A hA]
  apply ENNReal.tsum_le_tsum
  intro g
  by_cases hg:g∈A <;> simp [Set.indicator_apply,hg,hLe g]

end PaperGenerator
end R587
