module
public import R604.ActualSamplingGeometryAE
public import R604.ActualCanonicalNearestHeight
public import R604.ActualCanonicalNamedGeometry

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical
noncomputable section

def canonicalSampleHeight {m n s E r:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)
    (R:Fin r→Ambient n)(z:α):ℝ:=canonicalNearestHeight (P.D z) (P.t z) R

def canonicalSampleValid {m n s E r:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)(R:Fin r→Ambient n):Prop:=
  (∀z,0< |canonicalSampleHeight P R z-P.t z|)∧
  (∀z,|canonicalSampleHeight P R z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)∧
  (∀z,|canonicalSampleHeight P R z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z))

/-- Undefined or degenerate samples use an actual identity fallback.
Every valid sample has one literal comparison family, selected by
the common canonical source and canonical nearest height. -/
def PreparedCanonicalMarkerSource.totalFamily {m n s E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)(R:Fin r→Ambient n):
    ActualComparisonFamily n s (s*n) 1 α P.original:=
  if h:canonicalSampleValid P R then src.family R (canonicalSampleHeight P R) h.1 h.2.1 h.2.2
  else actualMarkerComparisonFamily (samplingAnalyticBudget_ge_one m n s E P.b Q)
    (fun z=>actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
    (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
    (fun z=>markerIdentityAnyDim (P.original z) (samplingAnalyticBudget_ge_one m n s E P.b Q) _)

theorem canonical_total_family_budget {m n s E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)(R:Fin r→Ambient n):
    (src.totalFamily R).B=samplingAnalyticBudget m n s P.b Q E∧
    ∀z,(src.totalFamily R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R):=by
  unfold PreparedCanonicalMarkerSource.totalFamily
  split <;> exact ⟨rfl,fun _=>rfl⟩

theorem actual_canonical_valid_ae {m n s E r:ℕ}{α:Type*}[Finite α]
    (P:SamplingPreparedCell m n s E α)(f:AmbientL2 n)(hf:f≠0):
    ∀ᵐR:Fin r→Ambient n∂Measure.pi (fun _=>actualSpectralProbability f),canonicalSampleValid P R:=by
  have hF:=ae_all_iff.mpr (fun z=>actualSampleMarker_good_ae (r:=r) (P.D z) (P.hac z) (P.ht z) f hf)
  have hN:=ae_all_iff.mpr (fun z=>actualSample_nearest_ae (r:=r) (P.D z) (P.hac z) (P.ht z) f hf)
  filter_upwards [hF,hN] with R hF hN
  have hA:∀z,0< |canonicalSampleHeight P R z-P.t z|∧
      |canonicalSampleHeight P R z-P.t z|=actualSampleRadius (P.D z) (P.t z) R∧
      |canonicalSampleHeight P R z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z):=by
    intro z
    obtain ⟨e,he,hρ,hEq,hDist,hNearest⟩:=hN z
    let S: Set ℝ:={u∈actualSampleMarkerSet (P.D z) R | |u-P.t z|=actualSampleRadius (P.D z) (P.t z) R}
    have hFinite:(actualSampleMarkerSet (P.D z) R).Finite:=
      (Set.finite_iUnion (fun i=>(hF z i).1)).insert (P.c z) |>.insert (P.a z)
    have hS:S.Finite:=hFinite.subset (fun u hu=>hu.1)
    let J:=hS.toFinset
    have hJ:J.Nonempty:=⟨e,hS.mem_toFinset.mpr ⟨he,hEq⟩⟩
    let u:=J.min' hJ
    have hu:u∈S:=hS.mem_toFinset.mp (J.min'_mem hJ)
    have hMin:∀v∈S,u≤v:=fun v hv=>J.min'_le v (hS.mem_toFinset.mpr hv)
    have H:canonicalSampleHeight P R z=u:=le_antisymm (csInf_le ⟨u,hMin⟩ hu)
      (le_csInf ⟨u,hu⟩ hMin)
    rw [H,hu.2]
    exact ⟨by rwa [hEq] at hρ, rfl,by rwa [hEq] at hDist⟩
  exact ⟨fun z=>(hA z).1,fun z=>(hA z).2.1,fun z=>(hA z).2.2⟩

end
end R604
