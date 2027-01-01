module
public import R604.ActualSamplingPreparedGeometry
public import R604.ActualSamplingPhysicalFamilies

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

def markerIdentityAnyDim {n s:ℕ}(v:Fin s→Ambient n){B:ℝ}(hB:1≤B)(bad:Set (Ambient n)):
    MarkerComparisonExpansion n s n v B bad := by
  cases n with
  | zero =>
    refine ⟨fun _ _=>0,fun _ _=>0,fun i=>?_,fun ξ hξ i j=>Fin.elim0 j⟩
    exact Subsingleton.elim _ _
  | succ n => exact markerIdentityExpansion v hB bad

/-- All sample-dependent comparison families are defined, but only the
genuinely regular samples are used to assert the lower-dimensional geometry.
No exceptional sample is discarded from the independent probability measure. -/
theorem actual_sampling_geometry_ae {m n s E r:ℕ}{α:Type*}[Finite α]
    (P:SamplingPreparedCell m n s E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
    (f:AmbientL2 n)(hf:f≠0):
    ∃F:(Fin r→Ambient n)→ActualComparisonFamily n s (s*n) 1 α P.original,
    ∃g:(Fin r→Ambient n)→α→SamplingGroupLabel m n s,
    ∃J:(Fin r→Ambient n)→Finset (SamplingGroupLabel m n s),
      (∀R,(F R).B=samplingAnalyticBudget m n s P.b Q E)∧
      (∀R z,(F R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
      ∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),
        (J R).card≤(samplingGroupCountPoly m n s P.b).eval E*(r+1)∧
        (∀z,g R z∈J R)∧
        ∀B∈J R,∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n)→Ambient n,
          GroupCarrier ((samplingGroupComplexityPoly m n s P.b).eval E) m S W∧
          ∀z,g R z=B→P.y z∈S∧W (P.y z)=(F R).w z:=by
  let K:=samplingAnalyticBudget m n s P.b Q E
  have hK:1≤K:=samplingAnalyticBudget_ge_one m n s E P.b Q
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
  have hChoice:∀R:Fin r→Ambient n,∃J:Finset (SamplingGroupLabel m n s),
      ∃F:ActualComparisonFamily n s (s*n) 1 α P.original,∃g:α→SamplingGroupLabel m n s,
      F.B=K∧(∀z,F.bad z=bad R z)∧
      (Regular R→J.card≤(samplingGroupCountPoly m n s P.b).eval E*(r+1)∧
        (∀z,g z∈J)∧∀B∈J,∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n)→Ambient n,
          GroupCarrier ((samplingGroupComplexityPoly m n s P.b).eval E) m S W∧
          ∀z,g z=B→P.y z∈S∧W (P.y z)=F.w z):=by
    intro R
    by_cases hr:Regular R
    · obtain ⟨J,F,g,hB,hBad,hCount,hg,hGeo⟩:=actual_sampling_prepared_geometry P Q hQ R hr.1 hr.2
      exact ⟨J,F,g,hB,hBad,fun _=>⟨hCount,hg,hGeo⟩⟩
    · let F:=actualMarkerComparisonFamily hK (bad R) (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
          (fun z=>markerIdentityAnyDim (P.original z) hK (bad R z))
      exact ⟨∅,F,fun _ _=>SAExpr.falsity,rfl,fun _=>rfl,fun h=>False.elim (hr h)⟩
  choose J F g hB hBad hGeo using hChoice
  exact ⟨F,g,J,hB,hBad,hReg.mono (fun R hR=>hGeo R hR)⟩

end
end R604
