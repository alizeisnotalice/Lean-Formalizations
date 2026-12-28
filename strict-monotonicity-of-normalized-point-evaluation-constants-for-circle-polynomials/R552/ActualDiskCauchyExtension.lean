module
public import R552.ActualDiskCauchy
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate Interval

/-- True analytic extension of the normalized boundary intensity, to an annulus
containing the unit circle. The second factor uses reflection and inversion. -/
def analyticAnnularDensity (F : ℂ→ℂ) (I : ℝ) (z : ℂ) : ℂ :=
    F z*conj (F (conj z⁻¹))/(I:ℂ)

theorem analyticAnnularDensity_eq {F : ℂ→ℂ} {I : ℝ} {z : ℂ} (hz : ‖z‖=1) :
    analyticAnnularDensity F I z=(‖F z‖^2/I:ℝ) := by
  have h : conj z⁻¹=z := by rw [Complex.inv_eq_conj hz,Complex.conj_conj]
  rw [analyticAnnularDensity,h,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_div]

theorem analyticAnnularDensity_analytic {F : ℂ→ℂ} {I R : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) {z : ℂ}
    (hz : 0<‖z‖) (hzR : ‖z‖<R) (hzinv : ‖z‖⁻¹<R) :
    AnalyticAt ℂ (analyticAnnularDensity F I) z := by
  have h1 := hF z (by simpa [Metric.mem_ball,dist_eq_norm] using hzR)
  have h2 : conj z⁻¹∈Metric.ball 0 R := by
    simpa [Metric.mem_ball,dist_eq_norm,norm_inv,Complex.norm_conj] using hzinv
  let U := (fun w : ℂ=>conj w) ⁻¹' Metric.ball 0 R
  have hD : DifferentiableOn ℂ (fun w => conj (F (conj w))) U := by
    intro w hw
    have H := ((hF (conj w) hw).differentiableAt.hasDerivAt.conj_conj).differentiableAt
    rw [Complex.conj_conj] at H
    exact H.differentiableWithinAt
  have H : AnalyticAt ℂ (fun w => conj (F (conj w))) z⁻¹ := hD.analyticOnNhd (Metric.isOpen_ball.preimage Complex.continuous_conj) _ h2
  exact (h1.mul (H.comp (analyticAt_id.inv (norm_pos_iff.mp hz)))).div_const

def annularCauchyProjection (D : ℂ→ℂ) (R : ℝ) (w : ℂ) : ℂ :=
    (2*(Real.pi:ℂ)*Complex.I)⁻¹ * (∮ z in C(0,R),(z-w)⁻¹*D z)

theorem annularCauchyProjection_contour_eq {D : ℂ→ℂ} {R : ℝ} (hR : 1<R)
    (hD : AnalyticOnNhd ℂ D (Metric.closedBall 0 R \ Metric.ball 0 1))
    {w : ℂ} (hw : ‖w‖<1) :
    annularCauchyProjection D R w=annularCauchyProjection D 1 w := by
  unfold annularCauchyProjection
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (c:=0) (r:=1)
    zero_lt_one hR.le (s:=∅) Set.countable_empty
  · apply ContinuousOn.mul
    · apply (continuous_id.sub continuous_const).continuousOn.inv₀
      intro z hz he
      have hz' := hz.2
      apply hz'
      change z-w=0 at he
      rw [sub_eq_zero.mp he]
      simpa [Metric.mem_ball,dist_eq_norm] using hw
    · exact hD.continuousOn
  · intro z hz
    have hz' : z∈Metric.closedBall 0 R \ Metric.ball 0 1 :=
      ⟨Metric.ball_subset_closedBall hz.1.1,fun h => hz.1.2 (Metric.ball_subset_closedBall h)⟩
    have hne : z-w≠0 := by
      intro he
      apply hz'.2
      rw [sub_eq_zero.mp he]
      simpa [Metric.mem_ball,dist_eq_norm] using hw
    exact (((differentiableAt_id.sub_const w).inv hne).mul (hD z hz').differentiableAt)

theorem annularCauchyProjection_analytic {D : ℂ→ℂ} {R : ℝ}
    (hD : ContinuousOn D (Metric.sphere 0 R)) (hR : 0<R) :
    AnalyticOnNhd ℂ (annularCauchyProjection D R) (Metric.ball 0 R) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro v hv
  have hns:v∉Metric.sphere 0 |R| := by
    rw [abs_of_pos hR]
    intro H
    exact (ne_of_lt (Metric.mem_ball.mp hv)) (Metric.mem_sphere.mp H)
  have hder := Complex.hasDerivAt_circleIntegral_sub_inv_smul (hD.circleIntegrable hR.le) hns
  exact (hder.const_mul _).differentiableAt.differentiableWithinAt

/-- On the inner disk this circular projection exactly agrees with the actual
Cauchy density transform, not merely a new independently chosen function. -/
theorem actual_diskCauchyProjection_eq {α : Multiset ℂ} {p r I : ℝ}
    (hMass : (∫ t : CirclePoint,(diskBoundaryDensity α p r I (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)=1)
    (hα : ∀ t∈α,‖t‖<1) (hr0 : 0<r) (hr1 : r<1)
    {w : ℂ} (hw : ‖w‖<1) :
    diskCauchyTransform α p r I w=annularCauchyProjection
      (analyticAnnularDensity (diskAnalyticPower α p r) I) 1 w := by
  let m (z : ℂ) : ℂ := (diskBoundaryDensity α p r I z:ℂ)
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have hden (t : CirclePoint) : z t-w≠0 := by intro h; have H := hu t; rw [sub_eq_zero.mp h] at H; linarith
  have hm : Continuous (fun t => m (z t)) := Complex.continuous_ofReal.comp
    ((diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).comp_continuous hz
      (fun t => by simpa [Metric.mem_closedBall,dist_eq_norm,hu]))
  have hK : Continuous (fun t => herglotzRieszKernel 0 w (z t)) := by
    simp only [herglotzRieszKernel_def,sub_zero]
    exact Continuous.div (f:=fun t=>z t+w) (g:=fun t=>z t-w) (hz.add continuous_const) (hz.sub continuous_const) hden
  have hi1 : Integrable (fun t=>m (z t)) circleProbability := hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun t=>herglotzRieszKernel 0 w (z t)*m (z t)) circleProbability := (hK.mul hm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (t : CirclePoint) : z t/(z t-w)*m (z t)=(m (z t)+herglotzRieszKernel 0 w (z t)*m (z t))/2 := by
    simp only [herglotzRieszKernel_def,sub_zero]
    field_simp [hden t]
    ring
  have hh : diskCauchyTransform α p r I w=
      Real.circleAverage (fun z => z/(z-w)*m z) 0 1 := by
    rw [diskCauchyTransform,diskBoundaryHerglotz,actual_circleAverage_haar,actual_circleAverage_haar]
    change (1+∫ t,herglotzRieszKernel 0 w (z t)*m (z t) ∂circleProbability)/2 = ∫t,z t/(z t-w)*m (z t) ∂circleProbability
    simp_rw [he]
    change (∫t,m (z t) ∂circleProbability)=1 at hMass
    rw [integral_div,integral_add hi1 hi2,hMass]
  rw [hh,Real.circleAverage_eq_circleIntegral (by norm_num : (1:ℝ)≠0)]
  unfold annularCauchyProjection
  congr 1
  apply circleIntegral.integral_congr (by norm_num)
  intro u hu
  have hnorm : ‖u‖=1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hu
  have hn : u≠0 := by intro h; simp [h] at hnorm
  change (u-0)⁻¹ • (u/(u-w)*m u)=(u-w)⁻¹ * analyticAnnularDensity (diskAnalyticPower α p r) I u
  rw [analyticAnnularDensity_eq hnorm]
  simp [m,diskBoundaryDensity,smul_eq_mul,hn,div_eq_mul_inv,mul_assoc] <;> ring
end R552
