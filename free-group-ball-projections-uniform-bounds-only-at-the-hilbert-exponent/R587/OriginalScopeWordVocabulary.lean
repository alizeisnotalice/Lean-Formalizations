module
public import R587.PublicPaperVocabulary
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder

inductive CornerLetter
  | gap
  | haar (i:ℕ) (s:Bool)
  deriving DecidableEq

section Letters
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def cornerLetterValue (Z:A)(U:ℕ→unitary A):CornerLetter→A
  | .gap=>Z
  | .haar i false=> (U i:A)
  | .haar i true=> ((U i)⁻¹:unitary A)

def cornerLetterProd (Z:A)(U:ℕ→unitary A)(w:List CornerLetter):A:=
  (w.map (cornerLetterValue Z U)).prod

abbrev CornerToken:=ℕ×Bool

def cornerTokenLetter (a:CornerToken):CornerLetter:=CornerLetter.haar a.1 a.2

def cornerOrient (U:ℕ→unitary A)(i:ℕ)(s:Bool):A:=
  cornerLetterValue 0 U (cornerTokenLetter (i,s))

end Letters
section Word
variable {A:Type*}[CStarAlgebra A]

def cornerGap (Q:A)(t:ℝ)(p q:Bool):A:=if p=q then Q else Q-t•1

def cornerWordTail (Q:A)(U:Bool→A)(t:ℝ)(p:Bool):List Bool→A
  | []=>Q
  | q::w=>cornerGap Q t p q*U q*cornerWordTail Q U t q w

def cornerWord (Q:A)(U:Bool→A)(t:ℝ):List Bool→A
  | []=>Q
  | p::w=>Q*U p*cornerWordTail Q U t p w

def allCornerSigns:ℕ→List (List Bool)
  | 0=>[[]]
  | m+1=>(allCornerSigns m).map (List.cons false)++(allCornerSigns m).map (List.cons true)

end Word
namespace PaperGenerator
open Set

def paperSignBlock {n:ℕ}(i:Fin n)(m:ℕ):Finset (List (Fin n×Bool)):=
  ((allCornerSigns m).map (fun w=>w.map (fun b=>(i,!b)))).toFinset

def paperPrefixBlocks {n:ℕ}(m:Fin n→ℕ):ℕ→Finset (List (Fin n×Bool))
  | 0=>{[]}
  | l+1=>if hl:l<n then
    (paperPrefixBlocks m l).biUnion (fun w=>(paperSignBlock ⟨l,hl⟩ (m ⟨l,hl⟩)).image (fun v=>w++v))
    else paperPrefixBlocks m l

end PaperGenerator
end R587
