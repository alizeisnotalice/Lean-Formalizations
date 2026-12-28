module
public import R552.ActualCircleExtremal
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem reflected_factor_boundary_norm {z b : ℂ} (hz : ‖z‖=1) :
    ‖z-b‖=‖1-conj b*z‖ := by
  have hunit : z*conj z=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have he : z-b=z*conj (1-conj b*z) := by
    simp only [map_sub,map_one,map_mul,starRingEnd_self_apply]
    calc _=z-b*(z*conj z) := by rw [hunit,mul_one]
      _=_ := by ring
  calc ‖z-b‖=‖z*conj (1-conj b*z)‖ := congrArg norm he
    _=_ := by rw [norm_mul,hz,one_mul,Complex.norm_conj]

theorem reflected_factor_disk_sq (r : ℝ) (b : ℂ) :
    ‖1-conj b*(r:ℂ)‖^2-‖(r:ℂ)-b‖^2=(1-r^2)*(1-‖b‖^2) := by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem actual_disk_minimizer_no_interior_roots {n : ℕ} {p r : ℝ}
    (hp : 0<p) (hr0 : 0<r) (hr1 : r<1)
    (a : CircleCoeff n) (ha : coeffEval a (r:ℂ)=1)
    (hm : coeffMoment p a=pointMinimum n p (r:ℂ)) :
    ∀ b : ℂ,‖b‖<1→¬(coeffPolynomial a).IsRoot b := by
  intro b hb hroot
  let P := coeffPolynomial a
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  change P=(X-C b)*Q at hQ
  have hPr : P.eval (r:ℂ)=1 := coeffPolynomial_eval a (r:ℂ) ▸ ha
  have hP : P≠0 := fun h => by simp [h] at hPr
  have hQn : Q≠0 := fun h => hP (by simp [hQ,h])
  let R : Polynomial ℂ := (1-C (conj b)*X)*Q
  have hPdeg : P.natDegree≤n := coeffPolynomial_degree a
  rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hQn,natDegree_X_sub_C] at hPdeg
  have hRdeg : R.natDegree≤n := by
    apply (natDegree_mul_le_of_le _ le_rfl).trans hPdeg
    have hD : (C (conj b)*X).natDegree≤1 :=
      natDegree_mul_le.trans (by simp)
    exact (natDegree_sub_le _ _).trans (max_le (by simp) hD)
  have hRr : 1<‖R.eval (r:ℂ)‖ := by
    have h1 : ‖(r:ℂ)-b‖*‖Q.eval (r:ℂ)‖=1 := by
      rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hPr
      simpa [norm_mul] using congrArg norm hPr
    have hsq := reflected_factor_disk_sq r b
    have hs : 0<(1-r^2)*(1-‖b‖^2) := mul_pos (by nlinarith) (by nlinarith [norm_nonneg b])
    have hlt : ‖(r:ℂ)-b‖<‖1-conj b*(r:ℂ)‖ := by
      by_contra! h
      have hh := mul_self_le_mul_self (norm_nonneg _) h
      nlinarith
    have hq : 0<‖Q.eval (r:ℂ)‖ := by
      by_contra! h; have he : ‖Q.eval (r:ℂ)‖=0 := le_antisymm h (norm_nonneg _)
      simp [he] at h1
    unfold R
    simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X,norm_mul]
    rw [←h1]
    exact mul_lt_mul_of_pos_right hlt hq
  let c : CircleCoeff n := fun i => R.coeff i
  have hRc : coeffPolynomial c=R := coeffPolynomial_recover R hRdeg
  have hcr : coeffEval c (r:ℂ)=R.eval (r:ℂ) := by rw [←coeffPolynomial_eval,hRc]
  have hmoment : coeffMoment p c=coeffMoment p a := by
    unfold coeffMoment
    apply integral_congr_ae
    filter_upwards with t
    unfold coeffBoundary
    rw [←coeffPolynomial_eval,←coeffPolynomial_eval,hRc,
      show coeffPolynomial a=P from rfl,hQ]
    unfold R
    simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X,norm_mul]
    rw [reflected_factor_boundary_norm (Circle.norm_coe _)]
  let d := ((R.eval (r:ℂ))⁻¹) • c
  have hd : coeffEval d (r:ℂ)=1 := by
    rw [coeffEval_smul,hcr,inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans hRr))]
  obtain ⟨e,he,hem,hmin⟩ := pointMinimum_attained (n:=n) hp (r:ℂ)
  have hmin' := hmin d hd
  rw [hem,←hm] at hmin'
  have ham : 0<coeffMoment p a := by
    apply coeffMoment_pos hp
    intro h
    simp [h,coeffEval] at ha
  have hsmall : coeffMoment p d<coeffMoment p a := by
    unfold d
    rw [coeffMoment_smul,hmoment,norm_inv]
    have hPow : ‖R.eval (r:ℂ)‖⁻¹^p<1 := by
      have hi : ‖R.eval (r:ℂ)‖⁻¹<1 := inv_lt_one_of_one_lt₀ hRr
      simpa using Real.rpow_lt_rpow (inv_nonneg.mpr (norm_nonneg _)) hi hp
    simpa using mul_lt_mul_of_pos_right hPow ham
  exact (not_lt_of_ge hmin') hsmall

end R552
