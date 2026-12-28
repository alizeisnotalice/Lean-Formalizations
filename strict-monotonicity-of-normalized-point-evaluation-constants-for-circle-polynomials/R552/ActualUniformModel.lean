module
public import R552.ActualWeightedCovariance
public import R552.ActualRootPotentialReduction
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

def uniformChord (t : CirclePoint) : ℝ := ‖1-(AddCircle.toCircle t:ℂ)‖/2
def uniformWeight (p : ℝ) (t : CirclePoint) : ℝ := uniformChord t ^ p
def uniformMoment (p : ℝ) : ℝ := ∫ t,uniformWeight p t ∂circleProbability
def uniformPoisson (ρ : ℝ) (t : CirclePoint) : ℝ := (toothKernel (ρ:ℂ) (AddCircle.toCircle t:ℂ)).re

def uniformRadiusR (p ρ : ℝ) : ℝ :=
    (∫ t,uniformWeight p t*uniformPoisson ρ t ∂circleProbability)/uniformMoment p
def uniformHeightR (p η : ℝ) : ℝ := uniformRadiusR p (Real.exp (-2*Real.pi*η))

theorem uniformChord_continuous : Continuous uniformChord :=
  (continuous_const.sub (continuous_induced_dom.comp AddCircle.continuous_toCircle)).norm.div_const _

theorem uniformChord_nonnegative (t : CirclePoint) : 0≤uniformChord t := by unfold uniformChord; positivity

theorem uniformChord_le_one (t : CirclePoint) : uniformChord t≤1 := by
  unfold uniformChord
  apply (div_le_iff₀ (by norm_num)).mpr
  have h := norm_sub_le (1:ℂ) (AddCircle.toCircle t:ℂ)
  norm_num [norm_one,Circle.norm_coe] at h
  simpa only [one_mul] using h

theorem uniformChord_arc (t : ℝ) :
    uniformChord (t:CirclePoint)=|Real.sin (t/2)| := by
  unfold uniformChord
  rw [circle_toCircle_real,norm_sub_rev,mul_comm (t:ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  ring

theorem uniformChord_half : uniformChord ((Real.pi/3:ℝ):CirclePoint)=1/2 := by
  rw [uniformChord_arc,show Real.pi/3/2=Real.pi/6 by ring,Real.sin_pi_div_six]
  norm_num

theorem uniformChord_one : uniformChord (Real.pi:CirclePoint)=1 := by
  rw [uniformChord_arc,Real.sin_pi_div_two,abs_one]

theorem uniformWeight_continuous {p : ℝ} (hp : 0<p) : Continuous (uniformWeight p) :=
  uniformChord_continuous.rpow_const (fun _ => Or.inr hp.le)

theorem uniformWeight_integrable {p : ℝ} (hp : 0<p) : Integrable (uniformWeight p) circleProbability :=
  (uniformWeight_continuous hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem uniformMoment_positive {p : ℝ} (hp : 0<p) : 0<uniformMoment p := by
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  apply (uniformWeight_continuous hp).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=circleProbability)
    (HasCompactSupport.of_compactSpace _) (fun x => Real.rpow_nonneg (uniformChord_nonnegative x) _)
    (x:=(Real.pi:CirclePoint))
  simp [uniformWeight,uniformChord_one]

theorem uniformWeight_mul {p q : ℝ} (hp : 0<p) (hq : 0<q) (t : CirclePoint) :
    uniformWeight (p+q) t=uniformWeight p t*uniformWeight q t := by
  unfold uniformWeight
  by_cases h : uniformChord t=0
  · simp [h,Real.zero_rpow hp.ne',Real.zero_rpow hq.ne',Real.zero_rpow (show p+q≠0 by linarith)]
  · exact Real.rpow_add (lt_of_le_of_ne (uniformChord_nonnegative t) (Ne.symm h)) _ _

theorem uniformPoisson_continuous {ρ : ℝ} (hρ0 : 0<ρ) (hρ1 : ρ<1) : Continuous (uniformPoisson ρ) := by
  have h : ‖(ρ:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ0]; exact hρ1
  exact Complex.continuous_re.comp (actual_toothKernel_inside_continuous h)

theorem uniformPoisson_formula {ρ : ℝ} (hρ0 : 0<ρ) (t : CirclePoint) :
    uniformPoisson ρ t=(1-ρ^2)/((1-ρ)^2+4*ρ*uniformChord t^2) := by
  let z : ℂ := AddCircle.toCircle t
  have hz : ‖z‖=1 := Circle.norm_coe _
  have he : z.re^2+z.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using
    (show Complex.normSq z=1 from by rw [Complex.normSq_eq_norm_sq,hz]; norm_num)
  change (toothKernel (ρ:ℂ) z).re=_
  unfold toothKernel uniformChord
  change ((z+(ρ:ℂ))/(z-(ρ:ℂ))).re=(1-ρ^2)/((1-ρ)^2+4*ρ*(‖1-z‖/2)^2)
  rw [Complex.div_re,Complex.normSq_eq_norm_sq,show ‖z-(ρ:ℂ)‖^2=(1-ρ)^2+ρ*‖z-1‖^2 from by simpa using radial_unit_chord_sq hz norm_one ρ,norm_sub_rev z 1]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,sub_zero]
  rw [←add_div,show (z.re+ρ)*(z.re-ρ)+z.im*z.im=1-ρ^2 by nlinarith]
  congr 1
  ring

theorem uniformPoisson_positive {ρ : ℝ} (hρ0 : 0<ρ) (hρ1 : ρ<1) (t : CirclePoint) :
    0<uniformPoisson ρ t := by
  rw [uniformPoisson_formula hρ0]
  apply div_pos (by nlinarith)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)

theorem uniformPoisson_antitone_chord {ρ : ℝ} (hρ0 : 0<ρ) (hρ1 : ρ<1) {x y : CirclePoint}
    (hxy : uniformChord x≤uniformChord y) : uniformPoisson ρ y≤uniformPoisson ρ x := by
  rw [uniformPoisson_formula hρ0,uniformPoisson_formula hρ0]
  apply div_le_div_of_nonneg_left (by nlinarith)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)
  · have h := mul_self_le_mul_self (uniformChord_nonnegative x) hxy
    nlinarith

theorem uniformPoisson_strict_antitone_chord {ρ : ℝ} (hρ0 : 0<ρ) (hρ1 : ρ<1) {x y : CirclePoint}
    (hxy : uniformChord x<uniformChord y) : uniformPoisson ρ y<uniformPoisson ρ x := by
  rw [uniformPoisson_formula hρ0,uniformPoisson_formula hρ0]
  apply div_lt_div_of_pos_left (by nlinarith)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)
  · have h := mul_self_lt_mul_self (uniformChord_nonnegative x) hxy
    nlinarith

theorem uniformPoisson_integral_one {ρ : ℝ} (hρ0 : 0<ρ) (hρ1 : ρ<1) :
    (∫ t,uniformPoisson ρ t ∂circleProbability)=1 := by
  have h : ‖(ρ:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ0]; exact hρ1
  have hi : Integrable (fun t : CirclePoint => toothKernel (ρ:ℂ) (AddCircle.toCircle t:ℂ)) circleProbability := (actual_toothKernel_inside_continuous h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold uniformPoisson
  change (∫ t,RCLike.re (toothKernel (ρ:ℂ) (AddCircle.toCircle t:ℂ)) ∂circleProbability)=1
  rw [integral_re hi,actual_toothKernel_mean h]
  norm_num

theorem uniformRadiusR_range {p ρ : ℝ} (hp : 0<p) (hρ0 : 0<ρ) (hρ1 : ρ<1) :
    0<uniformRadiusR p ρ ∧ uniformRadiusR p ρ<1 := by
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  let f := uniformWeight p
  let g := uniformPoisson ρ
  have hf : Continuous f := uniformWeight_continuous hp
  have hg : Continuous g := uniformPoisson_continuous hρ0 hρ1
  have hfg (t : CirclePoint) : 0≤f t*g t :=
    mul_nonneg (Real.rpow_nonneg (uniformChord_nonnegative t) _) (uniformPoisson_positive hρ0 hρ1 t).le
  have hfgp : 0<f (Real.pi:CirclePoint)*g (Real.pi:CirclePoint) := by
    simp [f,uniformWeight,uniformChord_one,g,uniformPoisson_positive hρ0 hρ1]
  have hi := (hf.mul hg).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=circleProbability)
    (HasCompactSupport.of_compactSpace _) hfg hfgp.ne'
  have hopp (x y : CirclePoint) : (f x-f y)*(g x-g y)≤0 := by
    rcases le_total (uniformChord x) (uniformChord y) with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.rpow_le_rpow (uniformChord_nonnegative _) h hp.le))
        (sub_nonneg.mpr (uniformPoisson_antitone_chord hρ0 hρ1 h))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (Real.rpow_le_rpow (uniformChord_nonnegative _) h hp.le))
        (sub_nonpos.mpr (uniformPoisson_antitone_chord hρ0 hρ1 h))
  have hstrict : ∃ x y,(f x-f y)*(g x-g y)<0 := by
    let x : CirclePoint := ↑(Real.pi/3)
    let y : CirclePoint := ↑Real.pi
    have he : uniformChord x<uniformChord y := by rw [uniformChord_half,uniformChord_one]; norm_num
    exact ⟨x,y,mul_neg_of_neg_of_pos
      (sub_neg.mpr (Real.rpow_lt_rpow (uniformChord_nonnegative _) he hp))
      (sub_pos.mpr (uniformPoisson_strict_antitone_chord hρ0 hρ1 he))⟩
  have hneg := actual_covariance_strict_nonpos (μ:=circleProbability) f g hf hg hopp hstrict
  rw [show (∫ t,g t ∂circleProbability)=1 from uniformPoisson_integral_one hρ0 hρ1,mul_one] at hneg
  exact ⟨div_pos hi (uniformMoment_positive hp), (div_lt_one (uniformMoment_positive hp)).mpr hneg⟩

end R552
