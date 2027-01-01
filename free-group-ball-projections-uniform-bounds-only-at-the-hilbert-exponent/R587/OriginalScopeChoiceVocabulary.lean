module
public import R587.PublicPaperVocabulary
public import Mathlib.GroupTheory.CoprodI
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open Monoid.CoprodI
universe u
variable {E J : Type u} [Group E] [DecidableEq E] [DecidableEq J]
abbrev factors (E J : Type u) : Bool → Type u
  | false => E
  | true => FreeGroup J
instance factorsGroup (b:Bool) : Group (factors E J b) := by cases b <;> dsimp [factors] <;> infer_instance
instance factorsDecEq (b:Bool) : DecidableEq (factors E J b) := by cases b <;> dsimp [factors] <;> infer_instance
abbrev G (E J : Type u) [Group E] := Monoid.CoprodI (factors E J)
abbrev W (E J : Type u) [Group E] := Word (factors E J)
def base : E →* G E J := Monoid.CoprodI.of (M:=factors E J) (i:=false)
def letters : FreeGroup J →* G E J := Monoid.CoprodI.of (M:=factors E J) (i:=true)
def token (a:J×Bool) : G E J := letters (FreeGroup.mk [a])
def allowed (b:Bool) (g:E) : Prop := b=true → g≠1
def nextFlag (a:J×Bool) (w:List (J×Bool)):Bool :=
  match w with | [] => false | c::_ => decide (c=flipLetter a)

inductive Choice (E J : Type u) [Group E] [DecidableEq J] : List (J×Bool) → Bool → Type u
  | last {b:Bool} (g:E) (h:allowed b g) : Choice E J [] b
  | next {a:J×Bool}{w:List (J×Bool)}{b:Bool}
      (g:E) (h:allowed b g) (tail:Choice E J w (nextFlag a w)): Choice E J (a::w) b

def Choice.headGap {w:List (J×Bool)}{b:Bool}: Choice E J w b → E
  | .last g _ => g
  | .next g _ _ => g

def Choice.groupWord {w:List (J×Bool)}{b:Bool}:Choice E J w b → G E J
  | .last g _ => base g
  | @Choice.next _ _ _ _ a _ _ g _ C => base g * token a * C.groupWord

def Choice.gaps {w:List (J×Bool)}{b:Bool}:Choice E J w b→List E
  | .last g _=>[g]
  | .next g _ C=>g::C.gaps
end ArbitraryGap
end R587
