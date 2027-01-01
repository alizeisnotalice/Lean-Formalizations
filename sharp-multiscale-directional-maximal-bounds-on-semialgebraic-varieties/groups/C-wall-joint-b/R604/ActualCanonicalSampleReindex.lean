module
public import R604.ActualCanonicalSampleFamily
public import R604.ActualIndependentSampleRestriction

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def canonicalFamilyFromHeights {m n s E:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (radius e:α→ℝ):ActualComparisonFamily n s (s*n) 1 α P.original:=
  if h:(∀z,0< |e z-P.t z|)∧(∀z,|e z-P.t z|=radius z)∧
      (∀z,|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)) then
    actualMarkerComparisonFamily (samplingAnalyticBudget_ge_one m n s E P.b Q)
      (fun z=>actualFiberMarkBad (P.D z) (P.t z) (radius z))
      (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
      (fun z=>let Ex:=src.expand z (e z) (h.1 z) (h.2.2 z)
        ⟨Ex.U,Ex.A,Ex.expansion,fun ξ hξ i j=>Ex.good ξ (by rw [h.2.1 z];exact hξ) i j⟩)
  else actualMarkerComparisonFamily (samplingAnalyticBudget_ge_one m n s E P.b Q)
    (fun z=>actualFiberMarkBad (P.D z) (P.t z) (radius z))
    (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
    (fun z=>markerIdentityAnyDim (P.original z) (samplingAnalyticBudget_ge_one m n s E P.b Q) _)

theorem canonical_totalFamily_eq_heights {m n s E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)(R:Fin r→Ambient n):
    src.totalFamily R=canonicalFamilyFromHeights src (fun z=>actualSampleRadius (P.D z) (P.t z) R)
      (canonicalSampleHeight P R):=by
  unfold PreparedCanonicalMarkerSource.totalFamily canonicalFamilyFromHeights
  unfold canonicalSampleValid
  split <;> rfl

/-- Identical physical sample ranges give exactly the same canonical
operators, including the bad projections and all coefficients. -/
theorem canonical_totalFamily_eq_range {m n s E r r':ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (R:Fin r→Ambient n)(R':Fin r'→Ambient n)(hRange:Set.range R=Set.range R'):
    src.totalFamily R=src.totalFamily R':=by
  have hSet:∀z,actualSampleMarkerSet (P.D z) R=actualSampleMarkerSet (P.D z) R':=by
    intro z
    unfold actualSampleMarkerSet
    congr 2
    ext u
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      have hRi:R i∈Set.range R':=by rw [←hRange];exact Set.mem_range_self i
      obtain ⟨j,hj⟩:=hRi
      exact ⟨j,by rwa [hj]⟩
    · rintro ⟨i,hi⟩
      have hRi:R' i∈Set.range R:=by rw [hRange];exact Set.mem_range_self i
      obtain ⟨j,hj⟩:=hRi
      exact ⟨j,by rwa [hj]⟩
  have hRad:(fun z=>actualSampleRadius (P.D z) (P.t z) R)=(fun z=>actualSampleRadius (P.D z) (P.t z) R'):=by
    funext z
    rw [actualSampleRadius_eq_nearest (P.D z) (P.ht z),actualSampleRadius_eq_nearest (P.D z) (P.ht z),hSet]
  have hHeight:canonicalSampleHeight P R=canonicalSampleHeight P R':=by
    funext z
    unfold canonicalSampleHeight canonicalNearestHeight
    rw [hSet z,congrFun hRad z]
  rw [canonical_totalFamily_eq_heights,canonical_totalFamily_eq_heights,hRad,hHeight]

end
end R604
