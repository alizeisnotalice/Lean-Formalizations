module
public import R552.ActualUniformBoundaryODE
public import R552.ActualHerglotzRadialDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformComplexWeight_nonnegative (p : ℝ) (z : ℂ) : 0≤uniformComplexWeight p z := by
  unfold uniformComplexWeight
  exact Real.rpow_nonneg (by positivity) _

def uniformBoundaryDerivative (p : ℝ) (s : ℂ) : ℝ :=
    ∫ t : CirclePoint, 2*uniformComplexWeight p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-s‖^2 ∂circleProbability

theorem actual_uniformBoundaryDerivative_integrable {p : ℝ} (hp : 1<p) :
    Integrable (fun t : CirclePoint => 2*uniformComplexWeight p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-1‖^2) circleProbability := by
  have hi := (rotated_chord_integrable (q:=p-2) (by linarith) (b:=1) norm_one).const_mul (2/(2:ℝ)^p)
  apply hi.congr
  filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
  simp only [map_one,one_mul]
  rw [norm_sub_rev (1:ℂ),uniformComplexWeight,Real.div_rpow (norm_nonneg _) (by norm_num : (0:ℝ)≤2),
    norm_sub_rev (1:ℂ) _,Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr ht))]
  norm_num
  ring

theorem actual_uniformBoundaryDerivative_positive {p : ℝ} (hp : 1<p) :
    0<uniformBoundaryDerivative p 1 := by
  let f (t : CirclePoint) := 2*uniformComplexWeight p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-1‖^2
  have hnn (t : CirclePoint) : 0≤f t := div_nonneg (mul_nonneg (by norm_num) (uniformComplexWeight_nonnegative p _)) (sq_nonneg _)
  have hn : ∀ᵐ t ∂circleProbability, f t>0 := by
    filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
    unfold f uniformComplexWeight
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ht))) (by norm_num)) _))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht)))
  unfold uniformBoundaryDerivative
  apply lt_of_le_of_ne (integral_nonneg hnn)
  intro h
  have hzero := (integral_eq_zero_iff_of_nonneg hnn (actual_uniformBoundaryDerivative_integrable hp)).mp h.symm
  have H : ∀ᵐ t ∂circleProbability,False := by filter_upwards [hn,hzero] with t hpos hz; exact hpos.ne' hz
  haveI : NeBot (ae circleProbability) := (MeasureTheory.ae_neBot).mpr (by infer_instance : NeZero circleProbability).ne
  exact (H.exists).choose_spec

theorem actual_uniform_radial_derivative_of_integrable {p : ℝ} (hp : 1<p) {s : ℂ}
    (hs : ‖s‖=1)
    (hInt : Integrable (fun t : CirclePoint => 2*uniformComplexWeight p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-s‖^2) circleProbability)
    (hS : Integrable (fun t : CirclePoint => toothKernel s (AddCircle.toCircle t:ℂ)*
      (uniformComplexWeight p (AddCircle.toCircle t:ℂ):ℂ)) circleProbability) :
    Tendsto (fun r : ℝ => (uniformHerglotz p ((r:ℂ)*s)-uniformHerglotz p s)/((r:ℂ)-1))
      (𝓝[<] 1) (𝓝 (-(uniformBoundaryDerivative p s:ℂ))) := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let V (t : CirclePoint) : ℝ := uniformComplexWeight p (z t)
  let F (r : ℝ) (t : CirclePoint) : ℂ :=
    (2*z t*s/((z t-(r:ℂ)*s)*(z t-s)))*(V t:ℂ)
  let g (t : CirclePoint) : ℝ := 2*(2*V t/‖z t-s‖^2)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hV : Continuous V := (uniformComplexWeight_continuous (by linarith : 0<p)).comp hz
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have ha : ∀ᵐ t ∂circleProbability,z t≠s := actual_circle_ae_ne hs
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 1/2≤r ∧ r<1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1/2:ℝ)<1 by norm_num))] with r hr1 hr2
    exact ⟨hr2.le,hr1⟩
  have hd : Tendsto (fun r : ℝ => ∫ t,F r t ∂circleProbability) (𝓝[<] 1)
      (𝓝 (∫ t,F 1 t ∂circleProbability)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun r => (((((continuous_const.mul hz).mul continuous_const).measurable.div
        (((hz.sub continuous_const).mul (hz.sub continuous_const)).measurable)).mul
        (Complex.continuous_ofReal.comp hV).measurable).aestronglyMeasurable)
    · filter_upwards [hr] with r hr
      filter_upwards [ha] with t ht
      unfold F g
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (uniformComplexWeight_nonnegative p (z t))]
      have H := mul_le_mul_of_nonneg_right (toothKernel_radial_derivative_bound (hu t) hs ht hr.1)
        (uniformComplexWeight_nonnegative p (z t))
      convert H using 1 <;> ring
    · exact hInt.const_mul 2
    · filter_upwards [ha] with t ht
      apply ContinuousAt.continuousWithinAt
      unfold F
      apply ContinuousAt.mul _ continuousAt_const
      exact continuousAt_const.div ((continuousAt_const.sub (Complex.continuous_ofReal.mul continuous_const).continuousAt).mul
        continuousAt_const) (by simp [sub_ne_zero.mpr ht])
  have hEq : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (uniformHerglotz p ((r:ℂ)*s)-uniformHerglotz p s)/((r:ℂ)-1)=
      ∫ t,F r t ∂circleProbability := by
    filter_upwards [hr] with r hr
    have hw : ‖(r:ℂ)*s‖<1 := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hs,mul_one,abs_of_nonneg (by linarith)]; exact hr.2
    have hK : Continuous (fun t : CirclePoint => toothKernel ((r:ℂ)*s) (z t)) := by
      unfold toothKernel
      exact (hz.add continuous_const).div (hz.sub continuous_const) fun t => sub_ne_zero.mpr fun h => by
        have H := hu t; rw [h] at H; linarith
    have hI : Integrable (fun t : CirclePoint => toothKernel ((r:ℂ)*s) (z t)*(V t:ℂ)) circleProbability :=
      (hK.mul (Complex.continuous_ofReal.comp hV)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [uniformHerglotz_haar,uniformHerglotz_haar,←integral_sub hI hS,←integral_div]
    apply integral_congr_ae
    filter_upwards [ha] with t ht
    have hden : z t≠(r:ℂ)*s := by intro h; have H := hu t; rw [h] at H; linarith
    change (toothKernel ((r:ℂ)*s) (z t)*(V t:ℂ)-toothKernel s (z t)*(V t:ℂ))/((r:ℂ)-1)=F r t
    rw [←sub_mul, mul_div_right_comm,toothKernel_radial_difference ht (ne_of_lt hr.2) hden]
  have hlim : (∫ t,F 1 t ∂circleProbability)=-(uniformBoundaryDerivative p s:ℂ) := by
    have H : ∀ᵐ t ∂circleProbability,F 1 t= -((2*V t/‖z t-s‖^2:ℝ):ℂ) := by
      filter_upwards [ha] with t ht
      unfold F
      have he := toothBoundaryDerivative_kernel hs (hu t) ht
      push_cast at he
      simp only [Complex.ofReal_one,one_mul,←pow_two]
      push_cast
      linear_combination -(V t:ℂ)*he
    rw [integral_congr_ae H,integral_neg,integral_complex_ofReal]
    rfl
  rw [hlim] at hd
  exact hd.congr' (hEq.mono fun r h => h.symm)


theorem actual_uniform_radial_limit {p : ℝ} (hp : 1<p) :
    Tendsto (fun r : ℝ => uniformHerglotz p (r:ℂ)/((r:ℂ)-1)) (𝓝[<] 1)
      (𝓝 (-(uniformBoundaryDerivative p 1:ℂ))) := by
  have h := actual_uniform_radial_derivative_of_integrable hp (s:=1) norm_one
    (actual_uniformBoundaryDerivative_integrable hp) (actual_uniform_seam_product_integrable hp)
  simpa only [actual_uniform_seam_zero hp,sub_zero,mul_one] using h


end R552
