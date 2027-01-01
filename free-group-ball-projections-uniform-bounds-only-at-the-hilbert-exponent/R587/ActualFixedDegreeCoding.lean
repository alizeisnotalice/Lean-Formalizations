module
public import R587.ActualCornerCodingDistribution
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
def paperFixedSkeletonLaw (D:SmallRadialProjection k)(m:Fin n→ℕ):PMF (CodingSkeleton n):=
  (paperSignPMF D m).map paperSkeletonOfList

theorem paperFixedSkeletonLaw_apply (D:SmallRadialProjection k)(m:Fin n→ℕ)(w:List (Fin n×Bool)):
  paperFixedSkeletonLaw D m (paperSkeletonOfList w)=paperSignPMF D m w:=by
  unfold paperFixedSkeletonLaw
  rw [PMF.map_apply,tsum_eq_single w]
  · simp
  · intro v hv
    rw [if_neg (fun h=>hv (paperSkeletonOfList_injective h.symm))]

theorem paperDegreeCodingSample_weight (D:SmallRadialProjection k)(m:Fin n→ℕ)
    (z:CodingSample n)(hz:codingSampleValid z)
    (hS:paperFixedSkeletonLaw D m z.skeleton≠0):
    codingMixture D (paperFixedSkeletonLaw D m) {z}=
      ENNReal.ofReal ((k:ℝ)*‖groupVNCoeffCLM (codingSampleWord (k:=k) z)
        ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k)‖^2):=by
  let w:=codingSkeletonList z.skeleton
  have hS':paperFixedSkeletonLaw D m z.skeleton=paperSignPMF D m w:=by
    rw [←paperSkeletonOfList_inverse z.skeleton]
    exact paperFixedSkeletonLaw_apply D m w
  have hw:w∈paperPrefixBlocks m n:=by
    by_contra h
    exact hS (by rw [hS',paperSignPMF_apply,if_neg h])
  obtain ⟨C,hC,hW⟩:=actual_gapChoice_from_tuple D z.skeleton.d z.skeleton.letters z.gaps hz
  let a:PaperSignGapIndex (paperPrefixBlocks m n):=⟨⟨w,hw⟩,C⟩
  have hE:paperSignGapWord (k:=k) a=codingSampleWord z:=by
    change FreeGroup.mk (C.pattern (k:=k)).word=FreeGroup.mk (patternOfGaps z.skeleton.d z.skeleton.letters z.gaps).word
    rw [hC]
  rw [codingMixture_singleton,←hE,paperDegreeSignGap_mass D m a,←hW,hS',paperSignPMF_apply,if_pos hw]
  rw [ENNReal.ofReal_mul (paperDegreeSignMass_nonneg D m w)]
  rfl

theorem actual_fixed_degree_coding_distribution (D:SmallRadialProjection k)(m:Fin n→ℕ):
    Measure.map (codingSampleWord (k:=k)) (codingMixture D (paperFixedSkeletonLaw D m))=
      (paperFourierPMF D (freePrefixProduct (paperDegreePoly D m) n) (paperDegreeProduct_norm_two D m)).toMeasure:=by
  let wLaw:=paperFixedSkeletonLaw D m
  let μ:=codingMixture D wLaw
  let φ:=codingSampleWord (n:=n) (k:=k)
  let X:=freePrefixProduct (paperDegreePoly D m) n
  let ν:Measure (PaperGroup n k):=(paperFourierPMF D X (paperDegreeProduct_norm_two D m)).toMeasure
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
    rw [←hz,codingMixture_word_singleton D wLaw z hvalid,paperDegreeCodingSample_weight D m z hvalid hs]
    unfold ν
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact le_rfl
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
