module
public import R587.ActualGapChoiceProbability
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set FreeGroup
variable {n k:ℕ}

def GapPattern.tokens : GapPattern n k→List (Fin n×Bool)
  | .last _=>[]
  | .next _ a b T=>(a,b)::T.tokens

theorem GapChoice.pattern_tokens {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    (C.pattern (k:=k)).tokens=w:=by
  induction C with
  | last g h=>rfl
  | next g h T ih=>simp only [GapChoice.pattern,GapPattern.tokens,ih]

theorem gapChoiceSet_disjoint {w v:List (Fin n×Bool)}(h:w≠v)(b c:Bool):
    Disjoint (gapChoiceSet n k w b) (gapChoiceSet n k v c):=by
  rw [Set.disjoint_left]
  rintro g ⟨C,rfl⟩ ⟨D,hD⟩
  have he:=congrArg FreeGroup.toWord hD
  rw [GapChoice.groupWord_toWord,GapChoice.groupWord_toWord] at he
  have hP:=GapPattern.word_injective_valid D.pattern_valid C.pattern_valid he
  have hT:=congrArg GapPattern.tokens hP
  rw [GapChoice.pattern_tokens,GapChoice.pattern_tokens] at hT
  exact h hT.symm

theorem gapChoiceFactor_coefficient_off (D:SmallRadialProjection k){w v:List (Fin n×Bool)}
    (hw:w≠v){b c:Bool}(C:GapChoice n v c):
    groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w b)=0:=by
  have hm:C.groupWord (k:=k)∉gapChoiceSet n k w b:=by
    intro he
    exact Set.disjoint_left.mp (gapChoiceSet_disjoint (k:=k) hw b c) he ⟨C,rfl⟩
  exact gapChoiceFactor_support D w b _ hm

theorem gapChoiceFactor_finset_coeff (D:SmallRadialProjection k)
    (S:Finset (List (Fin n×Bool)))(w:List (Fin n×Bool))(hw:w∈S)
    (a:List (Fin n×Bool)→ℂ)(C:GapChoice n w false):
    groupVNCoeffCLM (C.groupWord (k:=k)) (∑ v∈S,a v•gapChoiceFactor D v false)=
      a w*groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w false):=by
  classical
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_eq_single_of_mem w hw
  intro v hv hvw
  rw [gapChoiceFactor_coefficient_off D hvw C,mul_zero]

theorem gapChoiceFactor_finset_support (D:SmallRadialProjection k)
    (S:Finset (List (Fin n×Bool)))(a:List (Fin n×Bool)→ℂ):
    groupColumnSupported (∑ v∈S,a v•gapChoiceFactor D v false)
      (⋃v∈S,gapChoiceSet n k v false):=by
  intro g hg
  change groupVNCoeffCLM g _=0
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro v hv
  have hn:g∉gapChoiceSet n k v false:=fun he=>hg (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,he⟩⟩)
  rw [show groupVNCoeffCLM g (gapChoiceFactor D v false)=0 from gapChoiceFactor_support D v false g hn,mul_zero]

end PaperGenerator
end R587
