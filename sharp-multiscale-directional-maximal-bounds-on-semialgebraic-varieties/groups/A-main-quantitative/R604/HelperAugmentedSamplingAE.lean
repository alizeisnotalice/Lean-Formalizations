module
public import R604.HelperAugmentedSamplingGeometry
public import R604.ActualSamplingPhysicalFamilies

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

/-- All sample-dependent comparison families are defined, but only the
genuinely regular samples are used to assert the lower-dimensional geometry.
No exceptional sample is discarded from the independent probability measure. -/
theorem actual_augmented_sampling_geometry_ae {m n s q E r:ℕ}{α:Type*}[Finite α]
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (P:SamplingPreparedCell m n (s+q) E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
    (f:AmbientL2 n)(hf:f≠0):
    ∃F:(Fin r→Ambient n)→ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P),
    ∃g:(Fin r→Ambient n)→α→AugmentedSamplingLabel m n s q,
    ∃J:(Fin r→Ambient n)→Finset (AugmentedSamplingLabel m n s q),
      (∀R,(F R).Ψ=Ψ)∧
      (∀R,(F R).B=samplingAnalyticBudget m n (s+q) P.b Q (augmentedRootBudget m n E))∧
      (∀R z,(F R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
      ∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),
        (J R).card≤(augmentedSampleCountPoly m n s q P.b).eval E*(r+1)∧
        (∀z,g R z∈J R)∧
        ∀B∈J R,∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n+q)→Ambient n,
          GroupCarrier ((augmentedSampleCarrierPoly m n s q P.b).eval E) m S W∧
          ∀z,g R z=B→P.y z∈S∧W (P.y z)=Fin.addCases ((F R).w z) ((F R).signAt z):=by
  let K:=samplingAnalyticBudget m n (s+q) P.b Q (augmentedRootBudget m n E)
  have hK:1≤K:=samplingAnalyticBudget_ge_one m n (s+q) (augmentedRootBudget m n E) P.b Q
  let bad:=fun (R:Fin r→Ambient n) z=>actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R)
  let Regular:=fun (R:Fin r→Ambient n)=>
    (∀z i,(actualFiberMarkers (P.D z) (R i)).Finite) ∧
    (∀z,∃e∈actualSampleMarkerSet (P.D z) R,
      0< |e-P.t z|∧ |e-P.t z|=actualSampleRadius (P.D z) (P.t z) R∧
      |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z))
  have hReg:∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),Regular R:=by
    have hFin:=ae_all_iff.mpr (fun z=>actualSampleMarker_good_ae (r:=r) (P.D z) (P.hac z) (P.ht z) f hf)
    have hNear:=ae_all_iff.mpr (fun z=>actualSample_nearest_ae (r:=r) (P.D z) (P.hac z) (P.ht z) f hf)
    filter_upwards [hFin,hNear] with R hFin hNear
    refine ⟨fun z i=>(hFin z i).1,fun z=>?_⟩
    obtain ⟨e,he,hρ,hEq,hD,_⟩:=hNear z
    exact ⟨e,he,hρ,hEq,hD⟩
  have hChoice:∀R:Fin r→Ambient n,∃J:Finset (AugmentedSamplingLabel m n s q),
      ∃F:ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P),∃g:α→AugmentedSamplingLabel m n s q,
      F.Ψ=Ψ∧F.B=K∧(∀z,F.bad z=bad R z)∧
      (Regular R→J.card≤(augmentedSampleCountPoly m n s q P.b).eval E*(r+1)∧
        (∀z,g z∈J)∧∀B∈J,∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n+q)→Ambient n,
          GroupCarrier ((augmentedSampleCarrierPoly m n s q P.b).eval E) m S W∧
          ∀z,g z=B→P.y z∈S∧W (P.y z)=Fin.addCases (F.w z) (F.signAt z)):=by
    intro R
    by_cases hr:Regular R
    · obtain ⟨J,F,g,hΨF,hB,hBad,hCount,hg,hGeo⟩:=actual_augmented_sampling_geometry Ψ hΨ P Q hQ R hr.1 hr.2
      exact ⟨J,F,g,hΨF,hB,hBad,fun _=>⟨hCount,hg,hGeo⟩⟩
    · let F:=actualAugmentedMarkerComparisonFamily Ψ hΨ hK (bad R) (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
          (fun z=>markerIdentityAnyDim (augmentedSmoothOriginal P z) hK (bad R z)) (augmentedSignOriginal P)
          (fun z=>Filter.Eventually.of_forall (fun _ _ _=>rfl))
      exact ⟨∅,F,fun _ _=>SAExpr.falsity,rfl,rfl,fun _=>rfl,fun h=>False.elim (hr h)⟩
  choose J F g hΨF hB hBad hGeo using hChoice
  exact ⟨F,g,J,hΨF,hB,hBad,hReg.mono (fun R hR=>hGeo R hR)⟩

end
end R604
