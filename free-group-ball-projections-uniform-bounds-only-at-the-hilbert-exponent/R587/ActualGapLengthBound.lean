module
public import R587.PublicPaperVocabulary
public import R587.ActualGapStitching
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open FreeGroup
variable {n k:ℕ}

theorem base_code_length_le (a:PaperGenerator n k)(ha:a.category≤1):a.code.length≤3:=by
  rw [code_length,if_pos ha]
  omega

theorem base_overhead_le (g:PaperWord n k)(hg:IsBaseWord g):
    codeOverhead (prefixFamily n k) g≤6*g.length:=by
  induction g with
  | nil=>rfl
  | cons a as ih=>
    have h₁:=base_code_length_le a.1 (hg a (by simp))
    have ht:IsBaseWord as:=fun b hb=>hg b (by simp [hb])
    have h₂:=ih ht
    have h₃:= (codeOverhead_append_bounds (prefixFamily n k) (6+bitWidth n k)
      paperCode_bound [a] as).1
    rw [codeOverhead_singleton] at h₃
    change codeOverhead (prefixFamily n k) (a::as)≤2*a.1.code.length+codeOverhead (prefixFamily n k) as at h₃
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem isolatedGapLength_le (g:PaperWord n k)(hb:IsBaseWord g)(hc:cleanWord g):
    isolatedGapLength g≤7*g.length:=by
  rw [isolatedGapLength_eq g hc]
  have hh:=base_overhead_le g hb
  omega

theorem isolatedGapLength_nil : isolatedGapLength ([]:PaperWord n k)=0:=by
  rw [isolatedGapLength_eq _ List.isChain_nil]
  rfl

-- R587.PaperGenerator.baseLabel is defined in the literal public mathematical vocabulary.

theorem baseLabel_injective : Function.Injective (baseLabel (n:=n) (k:=k)):=by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [baseLabel,targetX] at hab ⊢

-- R587.PaperGenerator.baseWord is defined in the literal public mathematical vocabulary.

theorem baseWord_base (g:FreeGroup TargetLetter):IsBaseWord (baseWord (n:=n) (k:=k) g):=by
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  unfold baseLabel
  split <;> simp [category]

theorem baseWord_clean (g:FreeGroup TargetLetter):cleanWord (baseWord (n:=n) (k:=k) g):=by
  unfold baseWord
  exact cleanWord_map_inj baseLabel baseLabel_injective _ (toWord_cleanWord g)

theorem isolatedBaseGapLength_le (g:FreeGroup TargetLetter):
    isolatedGapLength (baseWord (n:=n) (k:=k) g)≤7*FreeGroup.norm g:=by
  have H:=isolatedGapLength_le (baseWord g) (baseWord_base (n:=n) (k:=k) g) (baseWord_clean g)
  simpa [baseWord,FreeGroup.norm] using H

end PaperGenerator
end R587
