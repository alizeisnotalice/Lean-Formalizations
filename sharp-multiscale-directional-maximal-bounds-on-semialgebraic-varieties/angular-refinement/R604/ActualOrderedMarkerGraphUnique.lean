module
public import R604.ActualPhysicalOrderedMarkerFormula

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem lastCoordinateGraph_value_unique {m:ℕ}(G:SAExpr (m+1))(hG:lastCoordinateGraph G.denotation)
    (y:Ambient m)(u v:ℝ)(hu:G.holds (concatAmbient y (scalarPoint u)))(hv:G.holds (concatAmbient y (scalarPoint v))):u=v:=by
  have H:=hG (concatAmbient y (scalarPoint u)) hu (concatAmbient y (scalarPoint v)) hv
    (fun i=>by simp [concatAmbient_cast])
  have H':=congrArg (fun X=>X (Fin.last m)) H
  simpa [concatAmbient_last] using H'

theorem actual_marker_ordered_step_unique {m D:ℕ}
    (R:SAExpr (m+1))(hRS:R.size≤D)(hRD:R.degree≤D)
    (Aright G:SAExpr (m+1))(hAr:lastCoordinateGraph Aright.denotation)(hG:lastCoordinateGraph G.denotation)
    (H:SAExpr (m+1))(hH:∀y:Ambient (m+1),H.holds y↔∃w:Ambient 2,(cadMarkerOrderedRaw R hRS hRD Aright G).holds (concatAmbient y w)):
    lastCoordinateGraph H.denotation:=by
  intro u hu v hv hBase
  let y:=parameterBase u
  have hy:y=parameterBase v:=by ext i;exact hBase i
  have huE:concatAmbient y (scalarPoint (u (Fin.last m)))=u:=parameterBase_last_concat u
  have hvE:concatAmbient y (scalarPoint (v (Fin.last m)))=v:=by rw [hy];exact parameterBase_last_concat v
  rw [←huE] at hu
  rw [←hvE] at hv
  have hTuple:∀h:ℝ,∀w:Ambient 2,concatAmbient (concatAmbient y (scalarPoint h)) w=cadTuplePoint y ![h,w 0,w 1]:=by
    intro h w
    have hW:w=concatAmbient (scalarPoint (w 0)) (scalarPoint (w 1)):=by ext i;fin_cases i <;> rfl
    calc
      _=concatAmbient (concatAmbient y (scalarPoint h)) (concatAmbient (scalarPoint (w 0)) (scalarPoint (w 1))):=congrArg _ hW
      _=concatAmbient (concatAmbient (concatAmbient y (scalarPoint h)) (scalarPoint (w 0))) (scalarPoint (w 1)):=(concatAmbient_assoc_last _ _ _).symm
      _=concatAmbient y (concatAmbient (concatAmbient (scalarPoint h) (scalarPoint (w 0))) (scalarPoint (w 1))):=by rw [concatAmbient_assoc_last y,concatAmbient_assoc_last]
      _=_:=by unfold cadTuplePoint;congr 1;ext i;fin_cases i <;> rfl
  obtain ⟨w,hw⟩:=(hH _).mp hu
  obtain ⟨w',hw'⟩:=(hH _).mp hv
  rw [hTuple,cadMarkerOrderedRaw_exact] at hw hw'
  have hC:=lastCoordinateGraph_value_unique Aright hAr y _ _ hw.1 hw'.1
  have hZ:=lastCoordinateGraph_value_unique G hG y _ _ hw.2.1 hw'.2.1
  have hEq:u (Fin.last m)=v (Fin.last m):=by
    rw [hw.2.2,hw'.2.2,hC,hZ]
  rw [←huE,←hvE,hEq]

end
end R604
