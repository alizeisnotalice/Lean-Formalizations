module
public import R552.ActualComparisonSymmetry
public import Mathlib.Analysis.Complex.Arg
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonBoundaryU (n : ℕ) (p : StrictExponent) (t : ℝ) : ℝ :=
  uniformAngleInverse (p:ℝ) p.2 (toothBoundaryAngle n p t)

def actualComparisonBoundaryD (n : ℕ) (p : StrictExponent) (t : ℝ) : ℝ :=
  ‖uniformBoundaryValue (p:ℝ) (periodicExp (actualComparisonBoundaryU n p t:ℂ))‖/
    ((uniformForcing (p:ℝ)).re*‖toothBoundaryValue n p (periodicExp t)‖*(2*Real.pi))

theorem actualComparisonBoundaryD_pos {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    0<actualComparisonBoundaryD n p t := by
  have hθ : toothBoundaryAngle n p t∈toothAngleInterval := by simpa [toothAngleInterval,neg_div] using abs_lt.mp (actual_toothBoundaryAngle_range p ht)
  have hu := (actual_uniformAngleInverse_right p.2 hθ).1
  have hH := actual_uniformGap_boundary_re_pos p.2 hu
  have hA := actual_toothGap_boundary_re_pos p ht
  unfold actualComparisonBoundaryD actualComparisonBoundaryU
  exact div_pos (norm_pos_iff.mpr (by intro h; rw [h,Complex.zero_re] at hH; linarith))
    (mul_pos (mul_pos (uniformForcing_re_pos (by linarith [p.2])) (norm_pos_iff.mpr (by intro h; rw [h,Complex.zero_re] at hA; linarith))) (by positivity))

theorem actualComparisonBoundaryD_complex {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    (uniformBoundaryValue (p:ℝ) (periodicExp (actualComparisonBoundaryU n p t:ℂ))/
      uniformForcing (p:ℝ)*(toothBoundaryValue n p (periodicExp t))⁻¹/(2*Real.pi:ℝ))=
    (actualComparisonBoundaryD n p t:ℂ) := by
  let A := toothBoundaryValue n p (periodicExp t)
  let B := uniformBoundaryValue (p:ℝ) (periodicExp (actualComparisonBoundaryU n p t:ℂ))
  let C := uniformForcing (p:ℝ)
  have hθ : toothBoundaryAngle n p t∈toothAngleInterval := by simpa [toothAngleInterval,neg_div] using abs_lt.mp (actual_toothBoundaryAngle_range p ht)
  have hu := actual_uniformAngleInverse_right p.2 hθ
  have ha : 0<A.re := actual_toothGap_boundary_re_pos p ht
  have hb : 0<B.re := actual_uniformGap_boundary_re_pos p.2 hu.1
  have ha0 : A≠0 := by intro h; rw [h,Complex.zero_re] at ha; linarith
  have hb0 : B≠0 := by intro h; rw [h,Complex.zero_re] at hb; linarith
  have harg : B.arg=A.arg := hu.2
  have hmul : (‖A‖:ℂ)*B=(‖B‖:ℂ)*A := by
    have H := (Complex.arg_eq_arg_iff ha0 hb0).mp harg.symm
    have Hn : (‖A‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr ha0
    field_simp [Hn] at H
    linear_combination -H
  have hc : 0<C.re := uniformForcing_re_pos (by linarith [p.2])
  have hci : C.im=0 := by unfold C uniformForcing; simp [Complex.mul_im]
  have hce : C=(C.re:ℂ) := Complex.ext rfl (by simpa using hci)
  have hc0 : C≠0 := by intro h; rw [h,Complex.zero_re] at hc; linarith
  have hAn : (‖A‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr ha0
  change B/C*A⁻¹/(2*Real.pi:ℝ)=(‖B‖/(C.re*‖A‖*(2*Real.pi)):ℝ)
  rw [hce]
  simp only [Complex.ofReal_re]
  push_cast
  field_simp [ha0,hAn,show (C.re:ℂ)≠0 from by exact_mod_cast hc.ne',show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]
  linear_combination hmul

theorem actualComparisonL_boundary_deriv_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {t : ℝ} (ht : toothGap n p t) :
    Tendsto (deriv (actualComparisonL n p)) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (actualComparisonBoundaryD n p t:ℂ)) := by
  let U (z : ℂ) := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  let u := actualComparisonBoundaryU n p t
  let j := rootsBefore n p t
  have hL := (actualComparisonL_boundary_limit hn p hp ht).mul_const ((2*Real.pi:ℝ):ℂ)
  have he : (actualComparisonBoundaryL n p t:ℂ)*((2*Real.pi:ℝ):ℂ)=(u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ) := by
    change (((j:ℝ)+u/(2*Real.pi):ℝ):ℂ)*((2*Real.pi:ℝ):ℂ)=_
    push_cast
    field_simp [show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]
    ring
  rw [he] at hL
  have HU : Tendsto U (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 ((u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))) := by
    apply hL.congr'
    filter_upwards with z
    change U z/((2*Real.pi:ℝ):ℂ)*((2*Real.pi:ℝ):ℂ)=U z
    exact div_mul_cancel₀ _ (by exact_mod_cast (show (2*Real.pi:ℝ)≠0 from by positivity))
  have hR : ∀ᶠ z : ℂ in 𝓝[upperHalfPlane] (t:ℂ), z.re∈Ioo (0:ℝ) (2*Real.pi) :=
      (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_mem (isOpen_Ioo.mem_nhds ⟨ht.1,ht.2.1⟩)
  have hUdom : ∀ᶠ z : ℂ in 𝓝[upperHalfPlane] (t:ℂ),actualToothMap n p z∈uniformToothDomain (p:ℝ) := by
    filter_upwards [hR,self_mem_nhdsWithin] with z hz hz'
    exact actualComparisonL_domain hn p hp hz' hz.1.le hz.2.le
  have hE : Tendsto (fun z=>periodicExp (U z)) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝[Metric.ball 0 1] (periodicExp (u:ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have H := (periodicExp_derivative ((u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))).continuousAt.tendsto.comp HU
      have he := periodicExp_int_period (u:ℂ) (j:ℤ)
      rw [Int.cast_natCast] at he
      rwa [he] at H
    · filter_upwards [hUdom] with z hz
      exact mem_ball_zero_iff.mpr (periodicExp_norm_lt (uniformToothInverse_right p.2 hz).1)
  have hB := (actual_uniformBoundaryValue_limit p.2 (periodicExp_real_unit u)).comp hE
  have hA := (actual_toothBoundaryValue_limit (n:=n) p (periodicExp_real_unit t)).comp (periodicExp_tendsto_disk (t:=t))
  have hA0 : toothBoundaryValue n p (periodicExp t)≠0 := by intro h; have H := actual_toothGap_boundary_re_pos p ht; rw [h,Complex.zero_re] at H; linarith
  have H := ((hB.div_const (uniformForcing (p:ℝ))).mul (hA.inv₀ hA0)).div_const ((2*Real.pi:ℝ):ℂ)
  rw [actualComparisonBoundaryD_complex p ht] at H
  apply H.congr'
  filter_upwards [hUdom,self_mem_nhdsWithin] with z hz hz'
  exact (actualComparisonL_derivative hn p hz' hz).deriv.symm

end R552
