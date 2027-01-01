module
public import R604.ActualMarkerGroupRecipes

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section

/-- The literal prepared cell data in Section 7: a fixed real base y,
a single open interval over each label, actual normalized columns
and positive derivative chains, fixed depths on this prepared cell,
and joint polynomial Boolean descriptions. No operator estimate,
sample-dependent comparison family or dimension descent is assumed. -/
structure SamplingPreparedCell (m n s E:ℕ)(α:Type*) where
  b:Fin s→ℕ
  V:Fin s→Set (Ambient m)
  S:Fin s→Ambient m→Set ℝ
  X:Fin s→ℕ→Ambient m→ℝ→Ambient n
  A:Fin s→ℕ→SAExpr ((m+1)+n)
  hAS:∀i j,(A i j).size≤E
  hAD:∀i j,(A i j).degree≤E
  hA:∀i j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
    (A i j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V i∧t∈S i y∧v=X i j y t
  y:α→Ambient m
  hy:∀z i,y z∈V i
  a:α→ℝ
  c:α→ℝ
  t:α→ℝ
  D:∀z,Fin s→FiberChainData n (a z) (c z)
  hac:∀z,a z<c z
  ht:∀z,t z∈Ioo (a z) (c z)
  hb:∀z i,(D z i).b=b i
  hDom:∀z i,S i (y z)=Ioo (a z) (c z)
  hX:∀z i j,j≤(D z i).b→∀u∈Ioo (a z) (c z),X i j (y z) u=(D z i).X j u
  Aleft:SAExpr (m+1)
  Aright:SAExpr (m+1)
  hLeft:lastCoordinateGraph Aleft.denotation
  hRight:lastCoordinateGraph Aright.denotation
  hLS:Aleft.size≤E
  hLD:Aleft.degree≤E
  hRS:Aright.size≤E
  hRD:Aright.degree≤E
  hLa:∀z,Aleft.holds (concatAmbient (y z) (scalarPoint (a z)))
  hRc:∀z,Aright.holds (concatAmbient (y z) (scalarPoint (c z)))
  K:ℝ
  hK:1≤K
  dw:α→Fin s→ℕ→ℝ→ℝ
  hwDer:∀z i j,j<(D z i).b→∀u∈Ioo (a z) (c z),HasDerivAt ((D z i).w j) (dw z i j u) u
  hRel:∀z i j,j<(D z i).b→∀u∈Ioo (a z) (c z),|dw z i j u/(D z i).w j u|≤K/markerDistance (a z) (c z) u

def SamplingPreparedCell.original {m n s E:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)
    (z:α)(i:Fin s):Ambient n:=chainExtended (P.D z i) 0 (P.t z)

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
