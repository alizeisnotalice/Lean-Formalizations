module
public import R604.HelperAugmentedConflictPartition
public import R604.ActualCanonicalSampleReindex
@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped Classical InnerProductSpace
noncomputable section

def canonicalAugmentedExpansion {m n s q E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (R:Fin r→Ambient n)(e:α→ℝ)
    (hρ:∀z,0< |e z-P.t z|)(hEq:∀z,|e z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:∀z,|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z))(z:α):
    MarkerComparisonExpansion n s n (augmentedSmoothOriginal P z) (samplingAnalyticBudget m n (s+q) P.b Q E)
      (actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R)):=
  let Ex:=src.expand z (e z) (hρ z) (hDist z)
  ⟨fun i=>Ex.U (Fin.castAdd q i),fun i=>Ex.A (Fin.castAdd q i),fun i=>Ex.expansion (Fin.castAdd q i),
   fun ξ hξ i j=>Ex.good ξ (by rwa [hEq z]) (Fin.castAdd q i) j⟩

def canonicalAugmentedFamily {m n s q E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(R:Fin r→Ambient n)(e:α→ℝ)
    (hρ:∀z,0< |e z-P.t z|)(hEq:∀z,|e z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:∀z,|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P):=
  actualAugmentedMarkerComparisonFamily Ψ hΨ (samplingAnalyticBudget_ge_one m n (s+q) E P.b Q)
    (fun z=>actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
    (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
    (canonicalAugmentedExpansion src R e hρ hEq hDist)
    (fun z=>augmentedSignAtMarker P z (e z)) (fun z=>augmented_prepared_marker_signs P R z (e z) (hρ z) (hEq z) (hDist z))

def canonicalAugmentedTotalFamily {m n s q E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(R:Fin r→Ambient n):
    ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P):=
  if h:canonicalSampleValid P R then canonicalAugmentedFamily src Ψ hΨ R (canonicalSampleHeight P R) h.1 h.2.1 h.2.2
  else actualAugmentedMarkerComparisonFamily Ψ hΨ (samplingAnalyticBudget_ge_one m n (s+q) E P.b Q)
    (fun z=>actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
    (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
    (fun z=>markerIdentityAnyDim (augmentedSmoothOriginal P z) (samplingAnalyticBudget_ge_one m n (s+q) E P.b Q) _)
    (augmentedSignOriginal P) (fun z=>Filter.Eventually.of_forall (fun _ _ _=>rfl))

theorem canonical_augmented_total_budget {m n s q E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(R:Fin r→Ambient n):
    (canonicalAugmentedTotalFamily src Ψ hΨ R).Ψ=Ψ∧
    (canonicalAugmentedTotalFamily src Ψ hΨ R).B=samplingAnalyticBudget m n (s+q) P.b Q E∧
    ∀z,(canonicalAugmentedTotalFamily src Ψ hΨ R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R):=by
  unfold canonicalAugmentedTotalFamily
  split <;> exact ⟨rfl,rfl,fun _=>rfl⟩

end
end R604
