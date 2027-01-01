module
public import R604.ActualUniformPreparedGroupBound
public import R604.ActualGroupChartCollection

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section

/-- Enlarge only the quantitative formula budget. The physical
vectors, normalized chains, and all original labels are unchanged. -/
def SamplingPreparedCell.rebudget {m n s D D':ℕ}{α:Type*}(P:SamplingPreparedCell m n s D α)
    (h:D≤D'):SamplingPreparedCell m n s D' α where
  b:=P.b
  V:=P.V
  S:=P.S
  X:=P.X
  A:=P.A
  hAS:=fun i j=>(P.hAS i j).trans h
  hAD:=fun i j=>(P.hAD i j).trans h
  hA:=P.hA
  y:=P.y
  hy:=P.hy
  a:=P.a
  c:=P.c
  t:=P.t
  D:=P.D
  hac:=P.hac
  ht:=P.ht
  hb:=P.hb
  hDom:=P.hDom
  hX:=P.hX
  Aleft:=P.Aleft
  Aright:=P.Aright
  hLeft:=P.hLeft
  hRight:=P.hRight
  hLS:=P.hLS.trans h
  hLD:=P.hLD.trans h
  hRS:=P.hRS.trans h
  hRD:=P.hRD.trans h
  hLa:=P.hLa
  hRc:=P.hRc
  K:=P.K
  hK:=P.hK
  dw:=P.dw
  hwDer:=P.hwDer
  hRel:=P.hRel

theorem SamplingPreparedCell.rebudget_original {m n s D D':ℕ}{α:Type*}(P:SamplingPreparedCell m n s D α)
    (h:D≤D'):(P.rebudget h).original=P.original:=rfl

/-- A receiver for the actual uniform preparation theorem. The first
branch keeps every lower-dimensional section on its original label
set; the second branch is an actual normalized physical cell with
exact signed (even zero) scaling of every original group direction.
This is not declared true here; it is the separate geometric lemma
whose construction is needed before using the analytic receiver. -/
def GroupPreparedPiece (m n s D:ℕ)(Q:ℕ[X])
    (J:Finset (Ambient (m+1)))(V:Ambient (m+1)→Fin s→Ambient (n+1)):Prop:=
  (∃S:Set (Ambient (m+1)),GroupCarrier D m S V∧∀z∈J,z∈S)∨
  (∃P:SamplingPreparedCell m (n+1) s D (↥J),P.K≤((Q.eval D:ℕ):ℝ)∧
    ∃c:(↥J)→Fin s→ℝ,∀z:(↥J),∀i,V z.val i=c z i • P.original z i)

def GroupPreparationAvailable (m n s:ℕ)(Q pCount pDegree:ℕ[X]):Prop:=
  ∀{D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient (n+1)},
    GroupCarrier D (m+1) S V→∀E:Finset (Ambient (m+1)),(∀z∈E,z∈S)→
    ∃F:Finset (Finset (Ambient (m+1))),F.card≤pCount.eval D∧
      F.biUnion id=E∧∀J∈F,GroupPreparedPiece m n s (pDegree.eval D) Q J V

end
end R604
