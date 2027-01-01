module
public import R587.ActualArbitraryGapNormalForms
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open Monoid.CoprodI
universe u
variable {E J : Type u} [Group E] [DecidableEq E] [DecidableEq J]
/-- Neither a free generator nor an E-gap can disappear in the actual
free-product encoding of an admissible skeleton. -/
theorem Choice.groupWord_injective_data {w v:List (J×Bool)}{b b':Bool}
    (C:Choice E J w b)(D:Choice E J v b')(h:C.groupWord=D.groupWord):
    w=v ∧ C.gaps=D.gaps:=by
  induction C generalizing v b' with
  | last g hg=>
    obtain ⟨hGap,hHead⟩:=(Choice.last g hg).equalLeading D h
    cases D with
    | last e he=>exact ⟨rfl,by simp only [Choice.gaps,List.cons.injEq,and_true];exact hGap⟩
    | next e he D=>simp at hHead
  | @next a w b g hg C ih=>
    obtain ⟨hGap,hHead⟩:=(Choice.next g hg C).equalLeading D h
    cases D with
    | last e he=>simp at hHead
    | @next c v b' e he D=>
      have hea:a=c:=by simpa using hHead
      change g=e at hGap
      subst c
      subst e
      have hTail:C.groupWord=D.groupWord:=mul_left_cancel h
      obtain ⟨hv,hG⟩:=ih D hTail
      exact ⟨by rw [hv],by simp only [Choice.gaps];rw [hG]⟩

end ArbitraryGap
end R587
