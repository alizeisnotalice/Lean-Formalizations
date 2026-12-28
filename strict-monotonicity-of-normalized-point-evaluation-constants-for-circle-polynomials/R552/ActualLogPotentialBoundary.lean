module
public import R552.ActualLogChord
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def radialLogIntegral (W : ℂ→ℝ) (q : ℝ × ℂ) : ℂ :=
    ∫ t : CirclePoint,Complex.log (1-(q.1:ℂ)/(AddCircle.toCircle t:ℂ))*
      (W (q.2*(AddCircle.toCircle t:ℂ)):ℂ) ∂circleProbability

theorem actual_radialLogIntegral_continuous {W : ℂ→ℝ} (hW : Continuous W) :
    ContinuousOn (radialLogIntegral W) radialParameterSet := by
  intro q hq
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let F (r : ℝ × ℂ) (t : CirclePoint) := Complex.log (1-(r.1:ℂ)/z t)*(W (r.2*z t):ℂ)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:ℂ) 1).bddAbove_image hW.norm.continuousOn
  let M := |C|+1
  have hM : 0<M := by dsimp [M]; positivity
  have hbound (r : ℝ × ℂ) (hr : r∈radialParameterSet) (t : CirclePoint) : |W (r.2*z t)|≤M := by
    have hunit : ‖r.2*z t‖=1 := by rw [norm_mul,mem_sphere_zero_iff_norm.mp hr.2,hu,mul_one]
    have H := hC ⟨r.2*z t,mem_sphere_zero_iff_norm.mpr hunit,rfl⟩
    change ‖W (r.2*z t)‖≤C at H
    rw [Real.norm_eq_abs] at H
    dsimp [M]; linarith [le_abs_self C]
  change Tendsto (fun r => ∫ t,F r t ∂circleProbability) (𝓝[radialParameterSet] q) (𝓝 (∫ t,F q t ∂circleProbability))
  apply tendsto_integral_filter_of_dominated_convergence (fun t => (|Real.log ‖z t-1‖|+2*Real.log 2+Real.pi)*M)
  · exact Eventually.of_forall fun r => (((measurable_const.sub (measurable_const.div hz.measurable)).clog).mul
      (Complex.continuous_ofReal.comp (hW.comp (continuous_const.mul hz))).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (actual_radialLogKernel_bound (hu t) ht hr.1) (hbound r hr t) (abs_nonneg _) (by positivity)
  · exact (((actual_logChord_integrable (s:=1)).abs.add (integrable_const (2*Real.log 2))).add
      (integrable_const Real.pi)).mul_const _
  · filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
    apply ContinuousAt.continuousWithinAt
    unfold F
    have hc : ContinuousAt (fun r : ℝ × ℂ => 1-(r.1:ℂ)/z t) q :=
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).div_const (z t))).continuousAt
    exact ((Complex.hasDerivAt_log (actual_radialLogKernel_slit (hu t) ht hq.1)).continuousAt.comp (f:=fun r : ℝ × ℂ => 1-(r.1:ℂ)/z t) hc).mul
      (Complex.continuous_ofReal.comp (hW.comp (continuous_snd.mul continuous_const))).continuousAt

theorem actual_radialLogIntegral_eq {W : ℂ→ℝ} {u : ℂ} (hu : ‖u‖=1) (r : ℝ) :
    radialLogIntegral W (r,u)=∫ t : CirclePoint,Complex.log (1-((r:ℂ)*u)/(AddCircle.toCircle t:ℂ))*
      (W (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability := by
  have hU : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have H := actual_circle_rotated_integral (fun z => Complex.log (1-((r:ℂ)*u)/z)*(W z:ℂ)) hu
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have he (t : CirclePoint) : ((r:ℂ)*u)/(u*z t)=(r:ℂ)/z t := by
    rw [mul_comm (r:ℂ) u,mul_div_mul_left _ _ hU]
  change (∫ t,Complex.log (1-((r:ℂ)*u)/(u*z t))*(W (u*z t):ℂ) ∂circleProbability)=_ at H
  simp_rw [he] at H
  exact H

theorem actualDiskLogPotential_boundary_limit {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : ‖s‖=1) (hs1 : s≠1) :
    Tendsto (actualDiskLogPotential n p) (𝓝[Metric.ball 0 1] s) (𝓝 (actualDiskLogPotential n p s)) := by
  let W := normalizedExtremalWeight n p
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hs; norm_num at hs
  let F (z : ℂ) : ℝ × ℂ := (‖z‖,z/(‖z‖:ℂ))
  have hF : ContinuousAt F s := continuous_norm.continuousAt.prodMk
    (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt (by simpa [hs]))
  have hFs : F s=(1,s) := by simp [F,hs]
  have hS : Tendsto F (𝓝[Metric.ball 0 1] s) (𝓝[radialParameterSet] (1,s)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hFs ▸ hF.continuousWithinAt,?_⟩
    have H : ∀ᶠ z : ℂ in 𝓝[Metric.ball 0 1] s,1/2<‖z‖ := by
      apply mem_nhdsWithin_of_mem_nhds
      exact (isOpen_lt continuous_const continuous_norm).mem_nhds (by change 1/2<‖s‖; rw [hs]; norm_num)
    filter_upwards [H,self_mem_nhdsWithin] with z hz hzb
    have hnorm : ‖z‖<1 := mem_ball_zero_iff.mp hzb
    have hz0 : ‖z‖≠0 := (lt_trans (by norm_num) hz).ne'
    refine ⟨⟨hz.le,hnorm.le⟩,mem_sphere_zero_iff_norm.mpr ?_⟩
    simp [F,norm_div,Complex.norm_real,abs_of_nonneg (norm_nonneg z),hz0]
  have hL0 : Tendsto (radialLogIntegral W) (𝓝[radialParameterSet] (1,s)) (𝓝 (radialLogIntegral W (1,s))) :=
    (actual_radialLogIntegral_continuous (normalizedExtremalWeight_continuous n p)) (1,s)
      (show (1,s)∈radialParameterSet from ⟨by norm_num,mem_sphere_zero_iff_norm.mpr hs⟩)
  have hLog := hL0.comp hS
  have hLog' : Tendsto (fun w => ∫ t : CirclePoint,Complex.log (1-w/(AddCircle.toCircle t:ℂ))*
      (W (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability) (𝓝[Metric.ball 0 1] s)
      (𝓝 (∫ t : CirclePoint,Complex.log (1-s/(AddCircle.toCircle t:ℂ))*(W (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)) := by
    rw [actual_radialLogIntegral_eq hs 1,Complex.ofReal_one,one_mul] at hLog
    apply hLog.congr'
    have H : ∀ᶠ z : ℂ in 𝓝[Metric.ball 0 1] s,‖z‖>0 := by
      apply mem_nhdsWithin_of_mem_nhds
      exact (isOpen_lt continuous_const continuous_norm).mem_nhds (by change 0<‖s‖; rw [hs]; norm_num)
    filter_upwards [H] with z hz
    have hu : ‖z/(‖z‖:ℂ)‖=1 := by simp [norm_div,Complex.norm_real,abs_of_pos hz,hz.ne']
    change radialLogIntegral W (‖z‖,z/(‖z‖:ℂ))=_
    rw [actual_radialLogIntegral_eq hu (‖z‖),show (‖z‖:ℂ)*(z/(‖z‖:ℂ))=z by field_simp [Complex.ofReal_ne_zero.mpr hz.ne']]
  have hlog : ContinuousAt (fun w : ℂ => Complex.log (1-w)) s :=
    (Complex.hasDerivAt_log (Or.inl (by rw [Complex.sub_re,Complex.one_re]; exact sub_pos.mpr (unit_real_lt_one hs hs1)))).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  exact hlog.continuousWithinAt.sub hLog'
end R552
