module
public import R604.ActualCanonicalSampleFamily
public import R604.ActualPhysicalNameHeightGraph
public import R604.ActualOrderedMarkerCount

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

def canonicalSampleGroupCountPoly (m n s r:ℕ)(b:Fin s→ℕ):ℕ[X]:=
  Polynomial.C (2+r*(s*(n+1)^2))+(namedSamplingCommonPoly m n s b)^s

theorem actual_canonical_named_marker_ae {m n s E r:ℕ}{α:Type*}[Finite α]
    (P:SamplingPreparedCell m n s E α)(f:AmbientL2 n)(hf:f≠0):
    ∀ᵐR:Fin r→Ambient n∂Measure.pi (fun _=>actualSpectralProbability f),
      ∀z:α,∃a:MarkName (Fin r) (s*(n+1)^2),
        physicalNameHeight P (fun i=>(R i,(0:ℝ))) z a=canonicalSampleHeight P R z:=by
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  have hFin:=ae_all_iff.mpr (fun z=>actualSampleMarker_good_ae (r:=r) (P.D z) (P.hac z) (P.ht z) f hf)
  have hNear:=ae_all_iff.mpr (fun z=>actualSample_nearest_ae (r:=r) (P.D z) (P.hac z) (P.ht z) f hf)
  have hRoots:∀ᵐR:Fin r→Ambient n∂Measure.pi (fun _=>μ),∀z:α,∀i:Fin r,
      actualFiberMarkers (P.D z) (R i)=
        {u|∃k:Fin (s*(n+1)^2),orderedMarkerHeight (P.D z) (R i) (k.val+1)<P.c z∧
          orderedMarkerHeight (P.D z) (R i) (k.val+1)=u}:=
    ae_all_iff.mpr (fun z=>ae_all_iff.mpr (fun i=>(measurePreserving_eval (fun _:Fin r=>μ) i).quasiMeasurePreserving.ae
      ((actualSpectralProbability_ac f).ae_le (orderedMarkerHeight_roster_ae (P.D z) (P.hac z)))))
  filter_upwards [hFin,hNear,hRoots] with R hFin hNear hRoots z
  obtain ⟨e,he,hρ,hEq,hDist,hNearest⟩:=hNear z
  let S:Set ℝ:={u∈actualSampleMarkerSet (P.D z) R| |u-P.t z|=actualSampleRadius (P.D z) (P.t z) R}
  have hF:(actualSampleMarkerSet (P.D z) R).Finite:=
    (Set.finite_iUnion (fun i=>(hFin z i).1)).insert (P.c z) |>.insert (P.a z)
  have hS:S.Finite:=hF.subset (fun u hu=>hu.1)
  let J:=hS.toFinset
  have hJ:J.Nonempty:=⟨e,hS.mem_toFinset.mpr ⟨he,hEq⟩⟩
  let u:=J.min' hJ
  have hu:u∈S:=hS.mem_toFinset.mp (J.min'_mem hJ)
  have hMin:∀v∈S,u≤v:=fun v hv=>J.min'_le v (hS.mem_toFinset.mpr hv)
  have H:canonicalSampleHeight P R z=u:=le_antisymm (csInf_le ⟨u,hMin⟩ hu)
    (le_csInf ⟨u,hu⟩ hMin)
  rw [H]
  rcases hu.1 with h|h|h
  · exact ⟨.inl 0,by simp [physicalNameHeight,h]⟩
  · exact ⟨.inl 1,by simp [physicalNameHeight,h]⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp h
    rw [hRoots z i] at hi
    obtain ⟨k,_,hk⟩:=hi
    exact ⟨.inr (i,k),hk⟩

/-- Canonical common sample level has a true bounded group roster.
This is the same family used in every dyadic pair, not a different
proof-specific choice. -/
theorem actual_canonical_sample_geometry_ae {m n s E r:ℕ}{α:Type*}[Fintype α]
    (P:SamplingPreparedCell m n s E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
    (f:AmbientL2 n)(hf:f≠0):
    ∀ᵐR:Fin r→Ambient n∂Measure.pi (fun _=>actualSpectralProbability f),
      ∃g:α→SamplingGroupLabel m n s,
        (Finset.univ.image g).card≤(canonicalSampleGroupCountPoly m n s r P.b).eval E∧
        ∀a∈Finset.univ.image g,∃U:Set (Ambient m),∃V:Ambient m→Fin (s*n)→Ambient n,
          GroupCarrier ((namedSamplingCarrierPoly m n s P.b).eval E) m U V∧
          ∀z,g z=a→P.y z∈U∧V (P.y z)=(src.totalFamily R).w z:=by
  filter_upwards [actual_canonical_named_marker_ae P f hf,actual_canonical_valid_ae (r:=r) P f hf] with R hName hValid
  choose name hNameEq using hName
  let x:=fun i=>(R i,(0:ℝ))
  choose G hG hGS hGD hGE using fun a:MarkName (Fin r) (s*(n+1)^2)=>actual_physical_name_height_graph P x a
  obtain ⟨Near,Far,g,_,_,hFar,hg,hGeo⟩:=actual_sampling_named_geometry_canonical P Q src R G hG hGS hGD name
    (canonicalSampleHeight P R) (fun z=>(hGE (name z) z _).mpr (hNameEq z).symm)
    hValid.1 hValid.2.1 hValid.2.2
  have hSub:Finset.univ.image g⊆Finset.univ.image Near∪Far:=by
    intro B hB
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
    rcases hg z with H|H
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨name z,Finset.mem_univ _,H.symm⟩)
    · exact Finset.mem_union_right _ H
  refine ⟨g,?_,?_⟩
  · have hCount:((Finset.univ:Finset (MarkName (Fin r) (s*(n+1)^2))).image Near).card≤2+r*(s*(n+1)^2):=by
      exact Finset.card_image_le.trans (by simp [MarkName,Fintype.card_sum,Fintype.card_prod])
    exact ((Finset.card_le_card hSub).trans (Finset.card_union_le _ _)).trans
      (by simpa [canonicalSampleGroupCountPoly] using Nat.add_le_add hCount hFar)
  · intro B hB
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
    obtain ⟨U,V,hU,H⟩:=hGeo (g z) ((hg z).imp (fun h=>⟨name z,h.symm⟩) id)
    refine ⟨U,V,hU,fun z' hz'=>?_⟩
    simpa only [PreparedCanonicalMarkerSource.totalFamily,dif_pos hValid] using H z' hz'

end
end R604
