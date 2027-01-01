module
public import R604.ActualOrderedMarkerGraphUnique

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Global single-valuedness of the real ordered-height graph, in addition
to its exact sampled physical values. This supplies actual near-marker
comparison recipes on arbitrary lower-dimensional parameter sets. -/
theorem actual_physical_ordered_marker_formula_graph {m n s E D:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α)(η:Ambient n)
    (R:SAExpr (m+1))(hRS:R.size≤D)(hRD:R.degree≤D)
    (hR:∀z:α,∀u:ℝ,R.holds (concatAmbient (P.y z) (scalarPoint u))↔u∈actualFiberMarkers (P.D z) η)
    (j:ℕ):
    ∃G:SAExpr (m+1),lastCoordinateGraph G.denotation∧G.size≤physicalOrderedMarkerBudget m D E j∧G.degree≤physicalOrderedMarkerBudget m D E j∧
      ∀z:α,∀h:ℝ,G.holds (concatAmbient (P.y z) (scalarPoint h))↔h=orderedMarkerHeight (P.D z) η j:=by
  induction j with
  | zero=>
    refine ⟨P.Aleft,P.hLeft,P.hLS,P.hLD,fun z h=>?_⟩
    change P.Aleft.holds (concatAmbient (P.y z) (scalarPoint h))↔h=P.a z
    constructor
    · intro hh
      have H:=P.hLeft (concatAmbient (P.y z) (scalarPoint h)) hh
        (concatAmbient (P.y z) (scalarPoint (P.a z))) (P.hLa z) (fun i=>by simp [concatAmbient_cast])
      have H':=congrArg (fun v=>v (Fin.last m)) H
      simpa [concatAmbient_last] using H'
    · rintro rfl;exact P.hLa z
  | succ j ih=>
    obtain ⟨G,hUnique,hGS,hGD,hG⟩:=ih
    let T:=cadMarkerOrderedRaw R hRS hRD P.Aright G
    have hT:=cadMarkerOrderedRaw_bound R hRS hRD P.Aright G P.hRS P.hRD hGS hGD
    obtain ⟨H,hHS,hHD,hH⟩:=actual_cad_quantitative_block_existential (n:=m+1) (m:=2) T hT.1 hT.2
    refine ⟨H,actual_marker_ordered_step_unique R hRS hRD P.Aright G P.hRight hUnique H hH,hHS,hHD,fun z h=>?_⟩
    have hTuple:∀w:Ambient 2,concatAmbient (concatAmbient (P.y z) (scalarPoint h)) w=cadTuplePoint (P.y z) ![h,w 0,w 1]:=by
      intro w
      have hW:w=concatAmbient (scalarPoint (w 0)) (scalarPoint (w 1)):=by ext i;fin_cases i <;> rfl
      calc
        _=concatAmbient (concatAmbient (P.y z) (scalarPoint h)) (concatAmbient (scalarPoint (w 0)) (scalarPoint (w 1))):=congrArg _ hW
        _=concatAmbient (concatAmbient (concatAmbient (P.y z) (scalarPoint h)) (scalarPoint (w 0))) (scalarPoint (w 1)):=(concatAmbient_assoc_last _ _ _).symm
        _=concatAmbient (P.y z) (concatAmbient (concatAmbient (scalarPoint h) (scalarPoint (w 0))) (scalarPoint (w 1))):=by rw [concatAmbient_assoc_last (P.y z),concatAmbient_assoc_last]
        _=_:=by unfold cadTuplePoint;congr 1;ext i;fin_cases i <;> rfl
    rw [hH]
    constructor
    · rintro ⟨w,hw⟩
      rw [hTuple w,cadMarkerOrderedRaw_exact] at hw
      have hc:w 0=P.c z:=by
        have H:=P.hRight (concatAmbient (P.y z) (scalarPoint (w 0))) hw.1
          (concatAmbient (P.y z) (scalarPoint (P.c z))) (P.hRc z) (fun i=>by simp [concatAmbient_cast])
        have H':=congrArg (fun v=>v (Fin.last m)) H
        simpa [concatAmbient_last] using H'
      have hz:(w 1)=orderedMarkerHeight (P.D z) η j:=(hG z _).mp hw.2.1
      rw [hc,hz] at hw
      simpa [orderedMarkerHeight,nextMarkerHeight,hR z] using hw.2.2
    · intro hh
      let w:Ambient 2:=scalarGraphPoint (P.c z) (orderedMarkerHeight (P.D z) η j)
      refine ⟨w,?_⟩
      rw [hTuple w,cadMarkerOrderedRaw_exact]
      refine ⟨?_,?_,?_⟩
      · simpa [w,scalarGraphPoint] using P.hRc z
      · simpa [w,scalarGraphPoint] using (hG z _).mpr rfl
      · simpa [w,scalarGraphPoint,orderedMarkerHeight,nextMarkerHeight,hR z] using hh

end
end R604
