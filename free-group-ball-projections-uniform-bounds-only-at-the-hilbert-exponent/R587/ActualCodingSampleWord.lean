module
public import R587.PublicPaperVocabulary
public import R587.ActualGapTupleCrosswalk
public import R587.ActualCornerWordFourier
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open Classical
variable {n k:ℕ}

-- R587.PaperGenerator.codingSkeletonList is defined in the literal public mathematical vocabulary.

theorem paperSkeletonOfList_inverse (s:CodingSkeleton n):paperSkeletonOfList (codingSkeletonList s)=s:=by
  rcases s with ⟨d,U⟩
  exact congrArg (fun x:Σ d:ℕ,Fin d→Fin n×Bool=>CodingSkeleton.mk x.1 x.2)
    (List.equivSigmaTuple.right_inv (⟨d,U⟩:Σ d:ℕ,Fin d→Fin n×Bool))

theorem codingSkeletonList_injective:Function.Injective (codingSkeletonList (n:=n)):=by
  intro a b h
  rw [←paperSkeletonOfList_inverse a,←paperSkeletonOfList_inverse b,h]

instance codingSkeletonCountable (n:ℕ):Countable (CodingSkeleton n):=
  Function.Injective.countable codingSkeletonList_injective

def codingSampleIndex (z:CodingSample n):Σd:ℕ,(Fin d→Fin n×Bool)×(Fin (d+1)→FreeRankTwo):=
  ⟨z.skeleton.d,z.skeleton.letters,z.gaps⟩

theorem codingSampleIndex_injective:Function.Injective (codingSampleIndex (n:=n)):=by
  rintro ⟨⟨d,U⟩,g⟩ ⟨⟨e,V⟩,h⟩ he
  have hd:d=e:=congrArg Sigma.fst he
  subst e
  have H:(U,g)=(V,h):=by
    simpa [codingSampleIndex] using Sigma.mk.inj_iff.mp he |>.2
  obtain ⟨hU,hg⟩:=Prod.mk.inj H
  subst V;subst h;rfl

instance codingSampleCountable (n:ℕ):Countable (CodingSample n):=
  Function.Injective.countable codingSampleIndex_injective

-- R587.PaperGenerator.paperGroupMeasurable is defined in the literal public mathematical vocabulary.
-- R587.PaperGenerator.paperGroupMeasurableSingleton is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.codingSampleWord is defined in the literal public mathematical vocabulary.

def codingSampleValid (z:CodingSample n):Prop:=skeletonValid z.skeleton.d z.skeleton.letters z.gaps

theorem patternOfGaps_tokens (d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo):
    (patternOfGaps (k:=k) d U g).tokens=List.ofFn U:=by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [patternOfGaps,GapPattern.tokens,ih,List.ofFn_succ]

theorem codingSampleWord_injOn_valid:
    Set.InjOn (codingSampleWord (n:=n) (k:=k)) {z|codingSampleValid z}:=by
  intro z hz y hy hzy
  have H:=congrArg FreeGroup.toWord hzy
  unfold codingSampleWord at H
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk,cleanWord_reduce _ (patternOfGaps_clean _ _ _ hz),
    cleanWord_reduce _ (patternOfGaps_clean _ _ _ hy)] at H
  have hP:=GapPattern.word_injective_valid (patternOfGaps_valid _ _ _) (patternOfGaps_valid _ _ _) H
  have hT:=congrArg GapPattern.tokens hP
  simp only [patternOfGaps_tokens] at hT
  have hS:z.skeleton=y.skeleton:=codingSkeletonList_injective hT
  rcases z with ⟨s,g⟩
  rcases y with ⟨v,h⟩
  change s=v at hS
  subst v
  have hg:g=h:=patternOfGaps_fixed_injective (k:=k) s.d s.letters g h H
  subst h
  rfl

theorem codingMixture_singleton (D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n))(z:CodingSample n):
    codingMixture D wLaw {z}=wLaw z.skeleton*gapProduct D z.skeleton.d z.skeleton.letters {z.gaps}:=by
  rw [codingMixture_apply,tsum_eq_single z.skeleton]
  · rcases z with ⟨s,g⟩
    have he:{x|CodingSample.mk s x∈({CodingSample.mk s g}:Set (CodingSample n))}={g}:=by ext x;simp
    rw [he]
  · intro s hs
    have he:{g|CodingSample.mk s g∈({z}:Set (CodingSample n))}=∅:=by
      ext g
      simp only [mem_setOf_eq,mem_singleton_iff,mem_empty_iff_false,iff_false]
      intro h
      exact hs (congrArg CodingSample.skeleton h)
    rw [he,measure_empty,mul_zero]

theorem codingMixture_word_singleton (D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n))
    (z:CodingSample n)(hz:codingSampleValid z):
    (Measure.map (codingSampleWord (k:=k)) (codingMixture D wLaw)) {codingSampleWord z}=
      codingMixture D wLaw {z}:=by
  rw [Measure.map_apply (measurable_of_countable _) (show MeasurableSet ({codingSampleWord z}:Set (PaperGroup n k)) from (Set.to_countable _).measurableSet)]
  apply measure_congr
  filter_upwards [codingMixture_valid_ae D wLaw] with y hy
  simp only [mem_preimage,mem_singleton_iff]
  exact ⟨fun h=>codingSampleWord_injOn_valid hy hz h,fun h=>congrArg (codingSampleWord (k:=k)) h⟩

end PaperGenerator
end R587
