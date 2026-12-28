module
public import R552.ActualHerglotzConstant
public import R552.ActualHerglotzRadialBound
public import R552.ActualToothWeightLipschitz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_circle_rotated_integral (f : ℂ → ℂ) {u : ℂ} (hu : ‖u‖=1) :
    (∫ t : CirclePoint,f (u*(AddCircle.toCircle t:ℂ)) ∂circleProbability)=
      ∫ t : CirclePoint,f (AddCircle.toCircle t:ℂ) ∂circleProbability := by
  let u' : Circle := ⟨u,by change u∈Metric.sphere (0:ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hu⟩
  let e := AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)
  let y := e.symm u'
  have hy : (AddCircle.toCircle y:ℂ)=u := by
    rw [←AddCircle.homeomorphCircle_apply (by positivity : (2*Real.pi)≠0)]
    exact congrArg Subtype.val (e.apply_symm_apply u')
  letI : circleProbability.IsAddRightInvariant := inferInstanceAs (Measure.IsAddRightInvariant
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have h := (measurePreserving_add_right circleProbability y).integral_comp
    (Homeomorph.addRight y).measurableEmbedding (fun t => f (AddCircle.toCircle t:ℂ))
  convert h using 1
  apply integral_congr_ae
  filter_upwards with t
  rw [AddCircle.toCircle_add,Circle.coe_mul,hy,mul_comm]

def radialHerglotzRegularized (W : ℂ → ℝ) (q : ℝ × ℂ) : ℂ :=
    (W q.2:ℂ)+∫ t : CirclePoint,toothKernel (q.1:ℂ) (AddCircle.toCircle t:ℂ)*
      ((W (q.2*(AddCircle.toCircle t:ℂ))-W q.2:ℝ):ℂ) ∂circleProbability

def radialParameterSet : Set (ℝ × ℂ) := Icc (1/2) 1 ×ˢ Metric.sphere 0 1

theorem regularizedKernel_bound {W : ℂ → ℝ} {L : NNReal}
    (hL : LipschitzOnWith L W (Metric.closedBall 0 1)) {q : ℝ × ℂ}
    (hq : q∈radialParameterSet) {z : ℂ} (hz : ‖z‖=1) (hz1 : z≠1) :
      ‖toothKernel (q.1:ℂ) z*((W (q.2*z)-W q.2:ℝ):ℂ)‖≤4*(L:ℝ) := by
  have hr : 1/2≤q.1 ∧ q.1≤1 := hq.1
  have hu : ‖q.2‖=1 := mem_sphere_zero_iff_norm.mp hq.2
  have hz' : ‖q.2*z‖=1 := by rw [norm_mul,hu,hz,mul_one]
  have h := hL.dist_le_mul (q.2*z) (mem_closedBall_zero_iff.mpr hz'.le) q.2 (mem_closedBall_zero_iff.mpr hu.le)
  rw [Real.dist_eq,dist_eq_norm,show q.2*z-q.2=q.2*(z-1) by ring,norm_mul,hu,one_mul] at h
  have hd := radial_unit_chord_lower hz (s:=1) norm_one hr.1
  simp only [mul_one] at hd
  have hs : 0<‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hdpos : 0<‖z-(q.1:ℂ)‖ := lt_of_lt_of_le (by positivity) hd
  have hnum : ‖z+(q.1:ℂ)‖≤2 := by
    have H := norm_add_le z (q.1:ℂ)
    rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hr.1])] at H
    linarith [hr.2]
  unfold toothKernel
  rw [norm_mul,norm_div,Complex.norm_real]
  calc _≤(2/‖z-(q.1:ℂ)‖)*((L:ℝ)*‖z-1‖) := by
        exact mul_le_mul (div_le_div_of_nonneg_right hnum hdpos.le) h (abs_nonneg _) (by positivity)
    _≤4*(L:ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hdpos).mpr
      nlinarith [mul_le_mul_of_nonneg_left hd (show 0≤(L:ℝ) from L.2)]

theorem radialHerglotzRegularized_continuous {W : ℂ→ℝ} (hc : Continuous W) {L : NNReal}
    (hL : LipschitzOnWith L W (Metric.closedBall 0 1)) :
    ContinuousOn (radialHerglotzRegularized W) radialParameterSet := by
  unfold radialHerglotzRegularized
  apply (Complex.continuous_ofReal.comp (hc.comp continuous_snd)).continuousOn.add
  intro q hq
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let F (r : ℝ × ℂ) (t : CirclePoint) : ℂ := toothKernel (r.1:ℂ) (z t)*
    ((W (r.2*z t)-W r.2:ℝ):ℂ)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have ha : ∀ᵐ t ∂circleProbability,z t≠1 := actual_circle_ae_ne (s:=1) norm_one
  change Tendsto (fun r => ∫ t,F r t ∂circleProbability) (𝓝[radialParameterSet] q) (𝓝 (∫ t,F q t ∂circleProbability))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 4*(L:ℝ))
  · exact Eventually.of_forall fun r => (((hz.add continuous_const).measurable.div
      (hz.sub continuous_const).measurable).mul (Complex.continuous_ofReal.comp
        ((hc.comp (continuous_const.mul hz)).sub continuous_const)).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ha] with t ht
    exact regularizedKernel_bound hL hr (hu t) ht
  · exact integrable_const _
  · filter_upwards [ha] with t ht
    apply ContinuousAt.continuousWithinAt
    unfold F toothKernel
    apply ContinuousAt.mul
    · apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · have H := radial_unit_chord_lower (hu t) (s:=1) norm_one hq.1.1
        rw [mul_one] at H
        have hpos : 0<‖z t-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
        exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity : 0<‖z t-1‖/2) H))
    · fun_prop

end R552
