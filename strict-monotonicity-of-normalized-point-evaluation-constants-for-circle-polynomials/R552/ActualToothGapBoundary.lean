module
public import R552.ActualToothChordAngles
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothGap (n : ℕ) (p : StrictExponent) (t : ℝ) : Prop :=
    0<t ∧ t<2*Real.pi ∧ (extremalPolynomial n p).eval (periodicExp (t:ℂ))≠0

theorem periodicExp_real_unit (t : ℝ) : ‖periodicExp (t:ℂ)‖=1 := by simp [periodicExp,Complex.norm_exp,Complex.mul_re]

theorem periodicExp_real_ne_one {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) : periodicExp (t:ℂ)≠1 := by
  intro h
  unfold periodicExp at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have hIm := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hIm
  have hk0 : 0<(k:ℝ) := by nlinarith [Real.pi_pos]
  have hk1 : (k:ℝ)<1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤2*Real.pi by positivity)]
  exact (show ¬(0<k ∧ k<1) by omega) ⟨by exact_mod_cast hk0,by exact_mod_cast hk1⟩

theorem unit_real_lt_one {w : ℂ} (hw : ‖w‖=1) (h1 : w≠1) : w.re<1 := by
  apply lt_of_le_of_ne ((Complex.re_le_norm w).trans_eq hw)
  intro h
  have H : w.re^2+w.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using
    (show Complex.normSq w=1 from by rw [Complex.normSq_eq_norm_sq,hw]; norm_num)
  have hi : w.im=0 := by nlinarith
  exact h1 (Complex.ext h (by simpa using hi))

theorem actual_toothGap_boundary_re_pos {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    0<(toothBoundaryValue n p (periodicExp t)).re := by
  rw [actual_toothBoundaryValue_re p (periodicExp_real_unit t)]
  exact toothWeight_positive p (periodicExp_real_unit t) (periodicExp_real_ne_one ht.1 ht.2.1) ht.2.2

def toothBoundaryMap (n : ℕ) (p : StrictExponent) (t : ℝ) : ℂ :=
    ((1+(n:ℝ)*p/2:ℝ):ℂ)*(t:ℂ)+Complex.I*(2*periodicRootLog 1 t+
      ((p:ℝ):ℂ)*(∑ s∈(extremalPolynomial n p).roots.toFinset,periodicRootLog s t)-
      Complex.log (toothBoundaryValue n p (periodicExp t)))-Complex.I*(Real.log (toothNormalization n p):ℂ)

theorem periodicRootLog_continuous_at_gap {t : ℝ} {s : ℂ} (hs : ‖s‖=1) (hne : periodicExp (t:ℂ)≠s) :
    ContinuousAt (periodicRootLog s) (t:ℂ) := by
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hs; norm_num at hs
  have hu : ‖periodicExp (t:ℂ)/s‖=1 := by rw [norm_div,hs,periodicExp_real_unit,div_one]
  have h1 : periodicExp (t:ℂ)/s≠1 := by intro h; rw [div_eq_iff hs0,one_mul] at h; exact hne h
  have hslit : 1-periodicExp (t:ℂ)/s∈Complex.slitPlane := Or.inl (by
    rw [Complex.sub_re,Complex.one_re]; exact sub_pos.mpr (unit_real_lt_one hu h1))
  unfold periodicRootLog
  have hc : ContinuousAt (fun z : ℂ => 1-periodicExp z/s) (t:ℂ) := continuousAt_const.sub ((periodicExp_derivative t).continuousAt.div_const s)
  exact ContinuousAt.comp (f:=fun z : ℂ => 1-periodicExp z/s) (Complex.hasDerivAt_log hslit).continuousAt hc

theorem actualToothMap_boundary_limit {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    Tendsto (actualToothMap n p) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (toothBoundaryMap n p t)) := by
  let S := (extremalPolynomial n p).roots.toFinset
  have hlogs (s : ℂ) (hs : s∈S) : Tendsto (periodicRootLog s) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (periodicRootLog s t)) := by
    have hne : periodicExp (t:ℂ)≠s := by
      intro he
      have hr := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp (by simpa [S] using hs)
      exact ht.2.2 (he ▸ hr)
    exact (periodicRootLog_continuous_at_gap (actual_extremal_root_property p (by simpa [S] using hs)).1 hne).continuousWithinAt
  have hseam : Tendsto (periodicRootLog 1) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (periodicRootLog 1 t)) :=
    (periodicRootLog_continuous_at_gap norm_one (periodicExp_real_ne_one ht.1 ht.2.1)).continuousWithinAt
  have hH := (actual_toothBoundaryValue_limit (n:=n) p (periodicExp_real_unit t)).comp (periodicExp_tendsto_disk (t:=t))
  have hlog := (Complex.hasDerivAt_log (show toothBoundaryValue n p (periodicExp t)∈Complex.slitPlane from
    Or.inl (actual_toothGap_boundary_re_pos p ht))).continuousAt.tendsto.comp hH
  have hSum := tendsto_finsetSum S hlogs
  have H : Tendsto (fun z : ℂ => ((1+(n:ℝ)*p/2:ℝ):ℂ)*z) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝 (((1+(n:ℝ)*p/2:ℝ):ℂ)*(t:ℂ))) := (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
  exact (H.add ((((hseam.const_mul 2).add (hSum.const_mul ((p:ℝ):ℂ))).sub hlog).const_mul Complex.I)).sub_const _

end R552
