module
public import R552.ActualToothRadialODELimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def rootApproachArc (s : ℂ) (ε θ t : ℝ) : ℂ := s*(1-(ε:ℂ)*Complex.exp (((θ*t:ℝ):ℂ)*Complex.I))

theorem actual_rootApproachArc_norm_sq {s : ℂ} (hs : ‖s‖=1) (ε θ t : ℝ) :
    ‖rootApproachArc s ε θ t‖^2=1+ε^2-2*ε*Real.cos (θ*t) := by
  unfold rootApproachArc
  rw [norm_mul,hs,one_mul,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
     Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,Complex.exp_re,Complex.exp_im,
     Complex.I_re,Complex.I_im,mul_zero,mul_one,neg_zero,Real.exp_zero,one_mul,add_zero]
  have h := Real.sin_sq_add_cos_sq (θ*t)
  linear_combination ε^2*h

theorem actual_rootApproachArc_dist {s : ℂ} (hs : ‖s‖=1) {ε : ℝ} (hε : 0<ε) (θ t : ℝ) :
    ‖rootApproachArc s ε θ t-s‖=ε := by
  unfold rootApproachArc
  rw [show s*(1-(ε:ℂ)*Complex.exp (((θ*t:ℝ):ℂ)*Complex.I))-s=
    -(s*(ε:ℂ)*Complex.exp (((θ*t:ℝ):ℂ)*Complex.I)) by ring]
  simp [norm_mul,hs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,Complex.norm_exp,Complex.mul_re]

theorem actual_rootApproachArc_derivative (s : ℂ) (ε θ t : ℝ) :
    HasDerivAt (rootApproachArc s ε θ) (Complex.I*(θ:ℂ)*(rootApproachArc s ε θ t-s)) t := by
  have hlin : HasDerivAt (fun r : ℝ => θ*r) θ t := by simpa using (hasDerivAt_id t).const_mul θ
  have hh := (angularExp_hasDerivAt (θ*t)).scomp t hlin
  have h := ((hasDerivAt_const t (1:ℂ)).sub (hh.const_mul (ε:ℂ))).const_mul s
  convert h using 1
  · rfl
  · simp only [Function.comp_def,rootApproachArc,zero_sub,Complex.real_smul]
    ring

theorem actual_rootApproachArc_exists {s w : ℂ} (hs : ‖s‖=1) (hw : ‖w‖<1) :
    ∃ ε θ : ℝ, 0<ε ∧ ε=‖w-s‖ ∧ |θ|<Real.pi/2 ∧
      rootApproachArc s ε θ 0=(1-(ε:ℂ))*s ∧ rootApproachArc s ε θ 1=w ∧
      ∀ t∈Icc (0:ℝ) 1,‖rootApproachArc s ε θ t‖<1 := by
  let a := (s-w)/s
  let ε := ‖a‖
  let θ := a.arg
  have hs0 : s≠0 := by intro he; rw [he,norm_zero] at hs; norm_num at hs
  have hws : s-w≠0 := sub_ne_zero.mpr (by intro he; rw [←he,hs] at hw; linarith)
  have hε : 0<ε := norm_pos_iff.mpr (div_ne_zero hws hs0)
  have hε' : ε=‖w-s‖ := by simp [ε,a,norm_div,hs,norm_sub_rev]
  have hre : 0<a.re := by
    have h : ‖w/s‖<1 := by rw [norm_div,hs,div_one]; exact hw
    have he : a=1-w/s := by unfold a; field_simp
    rw [he,Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt h)
  have hθ : |θ|<Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have h0 : rootApproachArc s ε θ 0=(1-(ε:ℂ))*s := by simp [rootApproachArc,mul_comm]
  have h1 : rootApproachArc s ε θ 1=w := by
    unfold rootApproachArc
    rw [mul_one,Complex.norm_mul_exp_arg_mul_I a]
    unfold a
    field_simp [hs0]
    ring
  have ht1 := actual_rootApproachArc_norm_sq hs ε θ 1
  rw [h1,mul_one] at ht1
  have hecos : ε<2*Real.cos θ := by
    by_contra! h
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr h),norm_nonneg w]
  refine ⟨ε,θ,hε,hε',hθ,h0,h1,?_⟩
  intro t ht
  have hab : |θ*t|≤|θ| := by rw [abs_mul,abs_of_nonneg ht.1]; nlinarith [abs_nonneg θ,ht.2,mul_nonneg (abs_nonneg θ) (sub_nonneg.mpr ht.2)]
  have hcos : Real.cos θ≤Real.cos (θ*t) := by
    rw [←Real.cos_abs θ,←Real.cos_abs (θ*t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ*t)) (by linarith [Real.pi_pos]) hab
  have H := actual_rootApproachArc_norm_sq hs ε θ t
  by_contra! h
  nlinarith [mul_pos hε (sub_pos.mpr (lt_of_lt_of_le hecos (mul_le_mul_of_nonneg_left hcos (by norm_num)))),
    norm_nonneg (rootApproachArc s ε θ t)]

end R552
