module
public import R604.ActualCanonicalSampleGeometry
public import R604.HelperAugmentedCanonicalNamedGeometry
public import R604.ActualPhysicalNameHeightGraph
public import R604.ActualOrderedMarkerCount

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

def augmentedCanonicalSampleGroupCountPoly (m n s q r:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  Polynomial.C (2+r*((s+q)*(n+1)^2))*augmentedNamedCountPoly m n s q b

/-- Canonical common sample level has a true bounded group roster.
This is the same family used in every dyadic pair, not a different
proof-specific choice. -/
theorem actual_augmented_canonical_sample_geometry_ae {m n s q E r:ℕ}{α:Type*}[Fintype α]
    (P:SamplingPreparedCell m n (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (f:AmbientL2 n)(hf:f≠0):
    ∀ᵐR:Fin r→Ambient n∂Measure.pi (fun _=>actualSpectralProbability f),
      ∃g:α→AugmentedSamplingLabel m n s q,
        (Finset.univ.image g).card≤(augmentedCanonicalSampleGroupCountPoly m n s q r P.b).eval E∧
        ∀a∈Finset.univ.image g,∃U:Set (Ambient m),∃V:Ambient m→Fin (s*n+q)→Ambient n,
          GroupCarrier ((augmentedNamedCarrierPoly m n s q P.b).eval E) m U V∧
          ∀z,g z=a→P.y z∈U∧V (P.y z)=Fin.addCases ((canonicalAugmentedTotalFamily src Ψ hΨ R).w z) ((canonicalAugmentedTotalFamily src Ψ hΨ R).signAt z):=by
  filter_upwards [actual_canonical_named_marker_ae P f hf,actual_canonical_valid_ae (r:=r) P f hf] with R hName hValid
  choose name hNameEq using hName
  let x:=fun i=>(R i,(0:ℝ))
  choose G hG hGS hGD hGE using fun a:MarkName (Fin r) ((s+q)*(n+1)^2)=>actual_physical_name_height_graph P x a
  obtain ⟨g,L,hL,hg,hGeo⟩:=actual_augmented_named_geometry_canonical P Q src R G hG hGS hGD name
    (canonicalSampleHeight P R) (fun z=>(hGE (name z) z _).mpr (hNameEq z).symm)
    hValid.1 hValid.2.1 hValid.2.2
  have hSub:Finset.univ.image g⊆Finset.univ.biUnion L:=by
    intro B hB
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
    exact Finset.mem_biUnion.mpr ⟨name z,Finset.mem_univ _,hg z⟩
  refine ⟨g,?_,?_⟩
  · apply ((Finset.card_le_card hSub).trans Finset.card_biUnion_le).trans
    apply (Finset.sum_le_sum (fun k _=>hL k)).trans_eq
    simp [augmentedCanonicalSampleGroupCountPoly,MarkName,Fintype.card_sum,Fintype.card_prod]
  · intro B hB
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
    obtain ⟨U,V,hU,H⟩:=hGeo (g z) ⟨name z,hg z⟩
    refine ⟨U,V,hU,fun z' hz'=>?_⟩
    unfold canonicalAugmentedTotalFamily
    rw [dif_pos hValid]
    exact H z' hz'

end
end R604
