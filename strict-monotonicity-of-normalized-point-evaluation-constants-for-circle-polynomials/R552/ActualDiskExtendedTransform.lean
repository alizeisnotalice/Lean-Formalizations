module
public import R552.ActualDiskCauchyExtension
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem diskAnalyticPower_wider {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    ∃R>1,AnalyticOnNhd ℂ (diskAnalyticPower α p r) (Metric.ball 0 R):=by
  classical
  let S:=insert r (α.toFinset.image fun t:ℂ=>‖t‖)
  have hS:S.Nonempty:=⟨r,Finset.mem_insert_self _ _⟩
  let a:=S.max' hS
  have ha0:0<a:=hr0.trans_le (Finset.le_max' S r (Finset.mem_insert_self _ _))
  have ha1:a<1:=by
    dsimp[a]
    have hm:=Finset.max'_mem S hS
    rcases Finset.mem_insert.mp hm with h|h
    · rw [h];exact hr1
    · obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h
      rw [←he]
      exact hα z (Multiset.mem_toFinset.mp hz)
  refine ⟨a⁻¹,(one_lt_inv₀ ha0).mpr ha1,?_⟩
  intro w hw
  have hnorm:‖w‖<a⁻¹:=by simpa [Metric.mem_ball,dist_zero_right] using hw
  have ha: a*‖w‖<1 := by nlinarith [mul_lt_mul_of_pos_left hnorm ha0, mul_inv_cancel₀ ha0.ne']
  have hr:r≤a:=Finset.le_max' S _ (Finset.mem_insert_self _ _)
  apply diskAnalyticPower_analyticAt
  · intro t ht
    have hmem:‖t‖∈S:=Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ht,rfl⟩)
    exact (mul_le_mul_of_nonneg_right (Finset.le_max' S _ hmem) (norm_nonneg w)).trans_lt ha
  · rw [abs_of_pos hr0]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg w)).trans_lt ha

/-- The genuine normalized Cauchy transform has an analytic extension to a
neighborhood of the closed disk, constructed by contour displacement in an
actual annulus. -/
theorem actual_disk_extended_transform {α:Multiset ℂ}{p r I:ℝ}
    (hMass:(∫t:CirclePoint,(diskBoundaryDensity α p r I (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)=1)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    ∃ M:ℂ→ℂ,AnalyticOnNhd ℂ M (Metric.closedBall 0 1) ∧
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
  have hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1):=(annularCauchyProjection_analytic hC (zero_lt_one.trans hQ)).mono
    (fun z hz=>Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hQ))
  refine ⟨M,hM,?_⟩
  intro w hw
  exact (annularCauchyProjection_contour_eq hQ hD hw).trans (actual_diskCauchyProjection_eq hMass hα hr0 hr1 hw).symm

end R552
