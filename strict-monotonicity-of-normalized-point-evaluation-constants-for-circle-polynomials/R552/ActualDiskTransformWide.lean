module
public import R552.ActualDiskExtendedTransform
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate
theorem actual_disk_extended_transform_wider {α:Multiset ℂ}{p r I:ℝ}
    (hMass:(∫t:CirclePoint,(diskBoundaryDensity α p r I (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)=1)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    ∃ S>1,∃ M:ℂ→ℂ,AnalyticOnNhd ℂ M (Metric.closedBall 0 S) ∧
       ∀ w:ℂ,‖w‖<1→M w=diskCauchyTransform α p r I w:=by
  obtain ⟨R,hR,hA⟩:=diskAnalyticPower_wider (p:=p) hα hr0 hr1
  let Q:ℝ:=(1+R)/2
  have hQ:1<Q:=by dsimp[Q];linarith
  have hQR:Q<R:=by dsimp[Q];linarith
  let D:=analyticAnnularDensity (diskAnalyticPower α p r) I
  have hD:AnalyticOnNhd ℂ D (Metric.closedBall 0 Q \ Metric.ball 0 1):=by
    intro w hw
    have h0:1≤‖w‖:=by by_contra! h;exact hw.2 (by simpa [Metric.mem_ball,dist_zero_right] using h)
    have h1:‖w‖≤Q:=by simpa [Metric.mem_closedBall,dist_zero_right] using hw.1
    have hp:0<‖w‖:=zero_lt_one.trans_le h0
    exact analyticAnnularDensity_analytic hA hp (h1.trans_lt hQR) (((inv_le_one₀ hp).mpr h0).trans_lt hR)
  let M:=annularCauchyProjection D Q
  have hC:ContinuousOn D (Metric.sphere 0 Q):=hD.continuousOn.mono (fun z hz=>by
    have hZ : ‖z‖=Q:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
    refine ⟨Metric.sphere_subset_closedBall hz,?_⟩
    intro hh
    have H:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hh
    linarith)
  let S:ℝ:=(1+Q)/2
  have hS:1<S:=by dsimp[S];linarith
  have hSQ:S<Q:=by dsimp[S];linarith
  have hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 S):=(annularCauchyProjection_analytic hC (zero_lt_one.trans hQ)).mono
    (fun z hz=>Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hSQ))
  refine ⟨S,hS,M,hM,?_⟩
  intro w hw
  exact (annularCauchyProjection_contour_eq hQ hD hw).trans (actual_diskCauchyProjection_eq hMass hα hr0 hr1 hw).symm

end R552
