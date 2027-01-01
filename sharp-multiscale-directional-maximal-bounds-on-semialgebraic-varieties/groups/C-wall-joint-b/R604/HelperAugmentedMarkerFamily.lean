module
public import R604.HelperAugmentedComparisonNorm
public import R604.HelperAugmentedNamedGeometry
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal InnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualAugmentedMarkerComparisonFamily {α:Type*}{n s q m:ℕ}
    {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}{B:ℝ}
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(hB:1≤B)
    (bad:α→Set (Ambient n))(hBad:∀z,MeasurableSet (bad z))
    (F:∀z,MarkerComparisonExpansion n s m (v z) B (bad z))
    (U:α→Fin q→Ambient n)
    (hU:∀z,∀ᵐξ:Ambient n∂volume,ξ∉bad z→∀i,actualComplexSign ⟪ξ,u z i⟫_ℝ=actualComplexSign ⟪ξ,U z i⟫_ℝ):
    ActualAugmentedComparisonFamily n s q (s*m) 1 α v u:=
  let C:=actualMarkerComparisonFamily hB bad hBad F
  { Ψ:=Ψ
    hΨ:=hΨ
    signAt:=U
    w:=C.w
    I:=C.I
    J:=C.J
    coeff:=C.coeff
    B:=C.B
    hB:=C.hB
    bad:=C.bad
    bad_meas:=C.bad_meas
    signGood:=hU
    part:=C.part
    expansion:=C.expansion
    good:=C.good }

theorem augmented_prepared_marker_signs {m n s q E r:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n (s+q) E α)(R:Fin r→Ambient n)(z:α)(e:ℝ)
    (hρ:0< |e-P.t z|)(hEq:|e-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:|e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ∀ᵐξ:Ambient n∂volume,ξ∉actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R)→
      ∀j,actualComplexSign ⟪ξ,augmentedSignOriginal P z j⟫_ℝ=actualComplexSign ⟪ξ,augmentedSignAtMarker P z e j⟫_ℝ:=by
  rw [←hEq]
  have he:e∈Icc (P.t z-|e-P.t z|) (P.t z+|e-P.t z|):=⟨by linarith [neg_abs_le (e-P.t z)],by linarith [le_abs_self (e-P.t z)]⟩
  filter_upwards [actual_marker_signs_stable (P.D z) (P.hac z) (P.ht z) hρ hDist he] with ξ hξ hG j
  exact hξ hG (Fin.natAdd s j)

theorem actual_augmented_named_family {m n s q E r:ℕ}{α β:Type*}
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (P:SamplingPreparedCell m n (s+q) E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
    (R:Fin r→Ambient n)(G:β→SAExpr (m+1))
    (hG:∀k,lastCoordinateGraph (G k).denotation)
    (hGS:∀k,(G k).size≤(physicalMarkHeightBudgetPoly m n (s+q)).eval E)
    (hGD:∀k,(G k).degree≤(physicalMarkHeightBudgetPoly m n (s+q)).eval E)
    (name:α→β)(e:α→ℝ)
    (he:∀z,(G (name z)).holds (concatAmbient (P.y z) (scalarPoint (e z))))
    (hρ:∀z,0< |e z-P.t z|)
    (hEq:∀z, |e z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:∀z, |e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ∃F:ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P),
    ∃g:α→AugmentedSamplingLabel m n s q,∃L:β→Finset (AugmentedSamplingLabel m n s q),
      F.Ψ=Ψ∧F.B=samplingAnalyticBudget m n (s+q) P.b Q E∧
      (∀z,F.bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
      (∀k,(L k).card≤(augmentedNamedCountPoly m n s q P.b).eval E)∧
      (∀z,g z∈L (name z))∧
      (∀B,(∃k,B∈L k)→∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n+q)→Ambient n,
        GroupCarrier ((augmentedNamedCarrierPoly m n s q P.b).eval E) m S W∧
        ∀z,g z=B→P.y z∈S∧W (P.y z)=Fin.addCases (F.w z) (F.signAt z)):=by
  obtain ⟨Ex,g,L,hCount,hg,hGeo⟩:=actual_augmented_named_geometry P Q hQ R G hG hGS hGD name e he hρ hEq hDist
  let F:=actualAugmentedMarkerComparisonFamily Ψ hΨ (samplingAnalyticBudget_ge_one m n (s+q) E P.b Q)
    (fun z=>actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
    (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _) Ex
    (fun z=>augmentedSignAtMarker P z (e z)) (fun z=>augmented_prepared_marker_signs P R z (e z) (hρ z) (hEq z) (hDist z))
  exact ⟨F,g,L,rfl,rfl,fun _=>rfl,hCount,hg,hGeo⟩

end
end R604
