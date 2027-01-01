module
public import R604.PublicPaperVocabulary
public import R604.ActualMarkerGroupRecipes

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: SamplingPreparedCell

-- Source declaration relocated unchanged to PublicPaperVocabulary: SamplingPreparedCell.original

def samplingRootPoly (m n:ℕ):ℕ[X]:=markerRootBudgetPoly m n+X+1

def samplingCommonPoly (m n s:ℕ)(b:Fin s→ℕ):ℕ[X]:=
  samplingRootPoly m n+X+1+∑i:Fin s,cadFarMarkerJointBudgetPoly m n (b i)

def samplingRecipePoly (m n s:ℕ)(b:Fin s→ℕ):ℕ[X]:=
  (cadNearVectorBudgetPoly m n).comp (samplingCommonPoly m n s b)+
    (∑i:Fin s,(cadFarVectorBudgetPoly m n (b i)).comp (samplingCommonPoly m n s b))+Polynomial.C (2+4*n)

def samplingGroupCountPoly (m n s:ℕ)(b:Fin s→ℕ):ℕ[X]:=
  Polynomial.C (2*s+2)*samplingRootPoly m n+(samplingCommonPoly m n s b)^s

def samplingGroupComplexityPoly (m n s:ℕ)(b:Fin s→ℕ):ℕ[X]:=
  (cadMarkerGroupBudgetPoly m n (s*n)).comp (samplingRecipePoly m n s b)

end
end R604
