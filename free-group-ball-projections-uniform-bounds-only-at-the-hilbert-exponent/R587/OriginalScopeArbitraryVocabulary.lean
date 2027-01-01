module
public import R587.OriginalScopeChoiceVocabulary
public import R587.OriginalScopeGroupTraceVocabulary
public import R587.OriginalScopeWordVocabulary
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open Set PaperGenerator Monoid.CoprodI
open scoped CStarAlgebra ComplexOrder
universe u
section LabelDefs
variable {E J:Type u}[Group E][DecidableEq E][DecidableEq J]
variable {n:ℕ}

def labeledToken (f:Fin n→J ) (a:Fin n×Bool):J×Bool:=(f a.1,a.2)

def finiteU (f:Fin n→J ) (i:ℕ):unitary (GroupVNType (G E J)):=
  if hi:i<n then groupLeftUnitary (token (E:=E) (f ⟨i,hi⟩,true)) else 1

def flags (w:List (J×Bool))(b:Bool):List Bool:=
  match w with
  | []=>[b]
  | a::w=>b::flags w (nextFlag a w)

end LabelDefs

abbrev ExactJ (E:Type u)(n:ℕ):=ULift.{u} (Fin n)

def exactLabels (E:Type u)(n:ℕ):Fin n→ExactJ E n:=fun a=>⟨a⟩

variable {E:Type u}[Group E][DecidableEq E]
variable {n:ℕ}

def publicDegreePoly (Q:TracialProjection (GroupVNType (G E (ExactJ E n))))
    (t:ℝ)(m:Fin n→ℕ)(i:ℕ):CornerType Q:=
  if hi:i<n then Polynomial.aeval (actualCornerRadial Q (finiteU (exactLabels E n)) t i)
    (cornerScalarPoly (cornerSigma t) (m ⟨i,hi⟩)) else 1

def publicDegreeProduct (Q:TracialProjection (GroupVNType (G E (ExactJ E n))))
    (t:ℝ)(m:Fin n→ℕ):GroupVNType (G E (ExactJ E n)):=
  ↑(freePrefixProduct (publicDegreePoly Q t m) n:CornerType Q)

def publicCoeff {Γ:Type u}[Group Γ][DecidableEq Γ](A:GroupVNType Γ)(g:Γ):ℂ:=
  (A.val deltaIdentity) g

def publicGapWeight (Q:TracialProjection (GroupVNType E))(t:ℝ)(b:Bool)(g:E):ℝ:=
  ‖publicCoeff (if b then Q.val-(t:ℂ)•1 else Q.val) g‖^2/(if b then t*(1-t) else t)

def cornerLabelValid (n:ℕ):CornerLetter→Prop
  | .gap=>True
  | .haar i _=>i<n

end ArbitraryGap
end R587
