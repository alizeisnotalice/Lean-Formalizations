module
public import R604.HelperAugmentedCanonicalFamily
public import R604.ActualCanonicalDyadicLevels
@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical InnerProductSpace
noncomputable section

def augmentedCanonicalFamilyFromHeights {m n s q E:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(radius e:α→ℝ):
    ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P):=
  if h:(∀z,0< |e z-P.t z|)∧(∀z,|e z-P.t z|=radius z)∧
      (∀z,|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)) then
    actualAugmentedMarkerComparisonFamily Ψ hΨ (samplingAnalyticBudget_ge_one m n (s+q) E P.b Q)
      (fun z=>actualFiberMarkBad (P.D z) (P.t z) (radius z))
      (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
      (fun z=>let Ex:=src.expand z (e z) (h.1 z) (h.2.2 z)
        ⟨fun i=>Ex.U (Fin.castAdd q i),fun i=>Ex.A (Fin.castAdd q i),fun i=>Ex.expansion (Fin.castAdd q i),
           fun ξ hξ i j=>Ex.good ξ (by rwa [h.2.1 z]) (Fin.castAdd q i) j⟩)
      (fun z=>augmentedSignAtMarker P z (e z)) (by
        intro z
        rw [←h.2.1 z]
        have he:e z∈Icc (P.t z-|e z-P.t z|) (P.t z+|e z-P.t z|):=⟨by linarith [neg_abs_le (e z-P.t z)],by linarith [le_abs_self (e z-P.t z)]⟩
        filter_upwards [actual_marker_signs_stable (P.D z) (P.hac z) (P.ht z) (h.1 z) (h.2.2 z) he] with ξ hξ hG j
        exact hξ hG (Fin.natAdd s j))
  else actualAugmentedMarkerComparisonFamily Ψ hΨ (samplingAnalyticBudget_ge_one m n (s+q) E P.b Q)
    (fun z=>actualFiberMarkBad (P.D z) (P.t z) (radius z))
    (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
    (fun z=>markerIdentityAnyDim (augmentedSmoothOriginal P z) (samplingAnalyticBudget_ge_one m n (s+q) E P.b Q) _)
    (augmentedSignOriginal P) (fun z=>Filter.Eventually.of_forall (fun _ _ _=>rfl))

theorem augmented_canonical_total_eq_heights {m n s q E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(R:Fin r→Ambient n):
    canonicalAugmentedTotalFamily src Ψ hΨ R=augmentedCanonicalFamilyFromHeights src Ψ hΨ
      (fun z=>actualSampleRadius (P.D z) (P.t z) R) (canonicalSampleHeight P R):=by
  unfold canonicalAugmentedTotalFamily augmentedCanonicalFamilyFromHeights
  unfold canonicalSampleValid
  split <;> rfl

theorem augmented_canonical_total_eq_range {m n s q E r r':ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(R:Fin r→Ambient n)(R':Fin r'→Ambient n)(hRange:Set.range R=Set.range R'):
    canonicalAugmentedTotalFamily src Ψ hΨ R=canonicalAugmentedTotalFamily src Ψ hΨ R':=by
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
  rw [augmented_canonical_total_eq_heights,augmented_canonical_total_eq_heights,hRad,hHeight]

end
end R604
