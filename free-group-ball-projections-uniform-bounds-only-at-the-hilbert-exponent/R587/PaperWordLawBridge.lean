module
public import R587.PublicPaperVocabulary
public import R587.ActualFixedDegreeCoding
public import R587.PaperCodingBridge
public import R587.PaperCornerBridge
@[expose] public section
noncomputable section
namespace R587
open PaperGenerator
open Filter MeasureTheory Set ProbabilityTheory Polynomial
open scoped ENNReal CStarAlgebra ComplexOrder
variable {n k:ℕ}
-- R587.paperPublicDegreePoly is defined in the literal public mathematical vocabulary.
-- R587.paperPublicDegreeProduct is defined in the literal public mathematical vocabulary.
-- R587.paperPublicCoeff is defined in the literal public mathematical vocabulary.
-- R587.paperPublicFourierLaw is defined in the literal public mathematical vocabulary.
theorem paperPublicDegreeProduct_eq (D:SmallRadialProjection k)(m:Fin n→ℕ):
  paperPublicDegreeProduct (paperProjection n D) m=↑(freePrefixProduct (paperDegreePoly D m) n):=rfl
theorem paperPublicFourierLaw_eq (D:SmallRadialProjection k)(m:Fin n→ℕ):
  paperPublicFourierLaw (paperPublicDegreeProduct (paperProjection n D) m)=
    (paperFourierPMF D (freePrefixProduct (paperDegreePoly D m) n) (paperDegreeProduct_norm_two D m)).toMeasure:=by
  classical
  ext S hS
  rw [paperPublicFourierLaw,Measure.sum_apply _ hS,PMF.toMeasure_apply _ hS]
  apply tsum_congr
  intro g
  rw [Measure.smul_apply,Measure.dirac_apply' _ hS]
  by_cases hg:g∈S
  · rw [Set.indicator_of_mem hg,Set.indicator_of_mem hg,smul_eq_mul,Pi.one_apply,mul_one]
    rfl
  · simp [hg]
theorem paperLemma3_1_word_law (D:PaperRadialProjection k)(m:Fin n→ℕ):
  ∃ Q:TracialProjection (PaperGenerator.PaperVN n k),
    (∀g:FreeRankTwo,paperPublicCoeff Q.val (paperBaseMap n k g)=(D.Q deltaIdentity) g) ∧
    (∀g:PaperGenerator.PaperGroup n k,g∉(paperBaseMap n k).range→paperPublicCoeff Q.val g=0) ∧
    ∃ wLaw:PMF (CodingSkeleton n),
      (∀s,wLaw s≠0→∀i:Fin n,((codingSkeletonList s).filter (fun a=>a.1=i)).length=m i) ∧
      (∀ᵐ z ∂paperCodingMixture D wLaw,skeletonValid z.skeleton.d z.skeleton.letters z.gaps) ∧
      (∀(d:ℕ)(U:Fin d→Fin n×Bool), iIndepFun (fun j (g:Fin (d+1)→FreeRankTwo)=>g j) (paperGapProduct D d U)) ∧
      (∀(d:ℕ)(U:Fin d→Fin n×Bool)(j:Fin (d+1)),
        IsProbabilityMeasure (paperGapLaw D (gapChoice d U j)) ∧
        Measure.map (fun g:Fin (d+1)→FreeRankTwo=>g j) (paperGapProduct D d U)=
          paperGapLaw D (gapChoice d U j)) ∧
      Measure.map (codingSampleWord (n:=n) (k:=k)) (paperCodingMixture D wLaw)=
          paperPublicFourierLaw (paperPublicDegreeProduct Q m):=by
  classical
  let E:=D.toActual
  let wLaw:=paperFixedSkeletonLaw E m
  refine ⟨paperProjection n E,?_,?_,wLaw,?_,?_,?_,?_,?_⟩
  · intro g
    exact actualSubgroupVN_coeff (paperBaseMap n k) paperBaseMap_injective ⟨D.Q,D.mem⟩ g
  · intro g hg
    exact actualSubgroupVN_coeff_off (paperBaseMap n k) paperBaseMap_injective ⟨D.Q,D.mem⟩ hg
  · intro z hz i
    let w:=codingSkeletonList z
    have hS:wLaw z=paperSignPMF E m w:=by
      dsimp [wLaw]
      rw [←paperSkeletonOfList_inverse z]
      exact paperFixedSkeletonLaw_apply E m w
    have hw:w∈paperPrefixBlocks m n:=by
      by_contra h
      exact hz (by rw [hS,paperSignPMF_apply,if_neg h])
    simpa [paperBlockFilter,w,i.isLt] using paperPrefixBlocks_count m hw i
  · rw [paperCodingMixture_eq]
    exact codingMixture_valid_ae E wLaw
  · intro d U
    rw [paperGapProduct_eq]
    exact gapProduct_indep E d U
  · intro d U j
    rw [paperGapLaw_eq,paperGapProduct_eq]
    exact ⟨inferInstance,(gapProduct_eval_law E d U j).map_eq⟩
  · rw [paperCodingMixture_eq,paperPublicFourierLaw_eq]
    exact actual_fixed_degree_coding_distribution E m

end R587
