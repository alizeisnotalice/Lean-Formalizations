module
public import R604.ActualOldNewLabelGap
public import R604.ActualCanonicalSampleFamily

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def physicalGapNearestName {m n s E:ℕ}{α β:Type*}(P:SamplingPreparedCell m n s E α)
    (R:β→Ambient n×ℝ)(z:α)(a b:MarkName β (s*(n+1)^2)):MarkName β (s*(n+1)^2):=
  if |physicalNameHeight P R z a-P.t z|≤|physicalNameHeight P R z b-P.t z| then a else b

theorem physical_gap_nearest_name_choice {m n s E:ℕ}{α β:Type*}(P:SamplingPreparedCell m n s E α)
    (R:β→Ambient n×ℝ)(z:α)(a b:MarkName β (s*(n+1)^2)):
    physicalGapNearestName P R z a b=a∨physicalGapNearestName P R z a b=b:=by
  unfold physicalGapNearestName
  split <;> simp

/-- The locally selected old or clipped-new endpoint name yields the
canonical common-level marker height of that whole independent sample. -/
theorem actual_physical_gap_canonical_name {m n s E r:ℕ}{α β:Type*}
    (P:SamplingPreparedCell m n s E α)(R:β→Ambient n×ℝ)(ι:Fin r≃β)
    (z:α)(a b:MarkName β (s*(n+1)^2))(hGap:physicalLabelGap P R z a b)
    (hAv:P.t z∉actualIndexedMarkerSet (P.D z) R):
    let R' := fun i=>(R (ι i)).1
    let e:=canonicalSampleHeight P R' z
    physicalNameHeight P R z (physicalGapNearestName P R z a b)=e∧
    0< |e-P.t z|∧ |e-P.t z|=actualSampleRadius (P.D z) (P.t z) R'∧
    |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z):=by
  dsimp only
  unfold physicalLabelGap at hGap
  dsimp only at hGap
  rw [actual_indexed_marker_set_eq (P.D z) R ι] at hGap hAv
  obtain ⟨hLt,hGt,hL,hU,hMax,hMin⟩:=hGap
  have H:=actual_nearest_gap_endpoint (P.D z) (fun i=>(R (ι i)).1) (P.ht z) hL hU hLt hGt hAv hMax hMin
  have hE:=canonicalNearestHeight_eq_gap (P.D z) (fun i=>(R (ι i)).1) (P.ht z) hL hU hLt hGt hAv hMax hMin
  unfold canonicalSampleHeight
  rw [hE]
  unfold physicalGapNearestName
  by_cases h:|physicalNameHeight P R z a-P.t z|≤|physicalNameHeight P R z b-P.t z|
  · rw [if_pos h,if_pos h]
    exact ⟨rfl,by simpa [h] using H.2⟩
  · rw [if_neg h,if_neg h]
    exact ⟨rfl,by simpa [h] using H.2⟩

end
end R604
