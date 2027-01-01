module
public import R604.ActualGroupChartGraph
public import R604.ActualGroupImage

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def groupChartBudgetPoly (a n s k:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly (k+s*n) (a+s*n)).comp
    (X+cadBudgetPoly a+Polynomial.C (2*(k+s*n)+4))+
  (cadExistBlockBudgetPoly k a).comp (cadBudgetPoly a+Polynomial.C (2*k+2))

theorem groupChartBudgetPoly_eval (a n s k D:ℕ):
    (groupChartBudgetPoly a n s k).eval D=
      cadExistBlockBudget (k+s*n) (a+s*n) (D+cadBudget a D+2*(k+s*n)+4)
      +cadExistBlockBudget k a (cadBudget a D+2*k+2):=by
  simp [groupChartBudgetPoly,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval,cadBudgetPoly_eval]
  ring

def chartPieceLabels {a:ℕ}{α:Type*}(E:Finset α)(y:α→Ambient a)(B:SAExpr a):Finset α:=
  E.filter fun z=>B.holds (y z)

/-- Genuine finite chart cover of the original arbitrary-parameter
carrier. Each piece has true free dimension at most k, explicit
polynomial graph complexity, and exact equality of the original
all-radius group maximal operator with its chart image. -/
theorem actual_group_chart_collection {a n s D k:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient n}
    (H:GroupCarrier D k S V){α:Type*}(E:Finset α)(y:α→Ambient a)(hy:∀z∈E,y z∈S):
    ∃L:Finset (SAExpr a),L.card≤cadBudget a D∧
      L.biUnion (chartPieceLabels E y)=E∧
      ∀B∈L,∃m:ℕ,m≤k∧
        ∃U:Set (Ambient m),∃W:Ambient m→Fin s→Ambient n,∃J:Finset (Ambient m),
          GroupCarrier ((groupChartBudgetPoly a n s m).eval D) m U W∧
          (∀u∈J,u∈U)∧J.card≤(chartPieceLabels E y B).card∧
          groupMaximal (chartPieceLabels E y B) (fun z=>V (y z))=groupMaximal J W:=by
  obtain ⟨L,hL,hProp,hCover,hUnique⟩:=actual_cad_semialgebraic_partition_preparation H.1 H.2.2
  refine ⟨L,hL,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨B,hB,hzB⟩:=Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hzB).1
    · intro hz
      obtain ⟨B,hB,hzB⟩:=hCover (y z) (hy z hz)
      exact Finset.mem_biUnion.mpr ⟨B,hB,Finset.mem_filter.mpr ⟨hz,hzB⟩⟩
  · intro B hB
    obtain ⟨hSub,hNon,hConn,hBS,hBD,C,hCm,hU⟩:=hProp B hB
    let J:=(chartPieceLabels E y B).image (fun z=>coordinateProjection C.e (y z))
    let W:=V∘C.f
    have hV:GroupCarrier D a S V:=⟨H.1,H.2.1,ambient_dimension_le _ _⟩
    have hG:=actual_group_chart_graph hV B hBS hBD hSub C
    rw [←groupChartBudgetPoly_eval] at hG
    have hInv:∀z∈chartPieceLabels E y B,
        coordinateProjection C.e (y z)∈C.U∧C.f (coordinateProjection C.e (y z))=y z:=by
      intro z hz
      have hY:y z∈B.denotation:=(Finset.mem_filter.mp hz).2
      have hY':y z∈C.f '' C.U:=C.range_eq.symm ▸ hY
      obtain ⟨u,hu,he⟩:=hY'
      rw [←he,C.inverse_coordinates u hu]
      exact ⟨hu,rfl⟩
    refine ⟨C.m,hCm,C.U,W,J,hG,?_,Finset.card_image_le,?_⟩
    · intro u hu
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
      exact (hInv z hz).1
    · exact actual_group_image_eq _ _ _ _ (fun z hz=>by dsimp [W];rw [(hInv z hz).2])

end
end R604
