module
public import R552.ActualDiskBoundaryRoots
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_disk_minimizer_no_boundary_root {n : ℕ} {p r : ℝ}
    (hp : 0<p) (hr0 : 0<r) (hr1 : r<1)
    (a : CircleCoeff n) (ha : coeffEval a (r:ℂ)=1)
    (hm : coeffMoment p a=pointMinimum n p (r:ℂ)) :
    ∀ b : ℂ,‖b‖=1→¬(coeffPolynomial a).IsRoot b := by
  intro b hb hroot
  let P := coeffPolynomial a
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  change P=(X-C b)*Q at hQ
  have hPr : P.eval (r:ℂ)=1 := (coeffPolynomial_eval a _).trans ha
  have hP : P≠0 := fun h => by simp [h] at hPr
  have hQr : Q.eval (r:ℂ)≠0 := by
    intro h; simp [hQ,h] at hPr
  have hQn : Q≠0 := fun h => by simp [h] at hQr
  have hPdeg : P.natDegree≤n := coeffPolynomial_degree a
  rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hQn,natDegree_X_sub_C] at hPdeg
  have hbb : conj b*b=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hb]; norm_num
  have hrel : boundaryRootReplacement b Q 1=C (-conj b)*P := by
    rw [hQ]
    unfold boundaryRootReplacement
    simp only [Complex.ofReal_one,one_mul]
    rw [show (1-C (conj b)*X : Polynomial ℂ)=C (-conj b)*(X-C b) by
      rw [mul_sub,←C_mul]
      rw [show -conj b*b=-(conj b*b) by ring,hbb]
      simp only [map_neg,map_one]
      ring]
    ring
  have hnorm (z : ℂ) : ‖(boundaryRootReplacement b Q 1).eval z‖=‖P.eval z‖ := by
    rw [hrel,eval_mul,eval_C,norm_mul,norm_neg,Complex.norm_conj,hb,one_mul]
  have hmoment : boundaryRootObjective p b Q 1=coeffMoment p a := by
    rw [←boundaryRootReplacement_moment,coeffMoment_eq_boundaryMoment]
    unfold boundaryMoment
    apply integral_congr_ae
    filter_upwards with t
    rw [hnorm]
  have hM : 0<boundaryRootObjective p b Q 1 := by
    rw [hmoment]
    apply coeffMoment_pos hp
    intro h; simp [h,coeffEval] at ha
  have hratio1 : boundaryRootRatio p b Q r 1=pointMinimum n p (r:ℂ) := by
    rw [boundaryRootRatio,hnorm,hPr,norm_one,Real.one_rpow,div_one,hmoment,hm]
  have hlocal : IsLocalMin (boundaryRootRatio p b Q r) 1 := by
    have hc : Continuous (fun t : ℝ => (boundaryRootReplacement b Q t).eval (r:ℂ)) := by
      simp only [boundaryRootReplacement_eval]
      exact ((continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).mul continuous_const)
    have hn : (boundaryRootReplacement b Q 1).eval (r:ℂ)≠0 := by
      apply norm_pos_iff.mp; rw [hnorm,hPr,norm_one]; positivity
    have hev : ∀ᶠ t in 𝓝 (1:ℝ), (boundaryRootReplacement b Q t).eval (r:ℂ)≠0 :=
      hc.continuousAt.eventually_ne hn
    filter_upwards [hev] with t ht
    let R := boundaryRootReplacement b Q t
    have hRd : R.natDegree≤n := boundaryRootReplacement_degree hPdeg b t
    let c : CircleCoeff n := fun i => R.coeff i
    have hcR : coeffPolynomial c=R := coeffPolynomial_recover R hRd
    have hcr : coeffEval c (r:ℂ)=R.eval (r:ℂ) := by rw [←coeffPolynomial_eval,hcR]
    let d := (R.eval (r:ℂ))⁻¹ • c
    have hd : coeffEval d (r:ℂ)=1 := by rw [coeffEval_smul,hcr,inv_mul_cancel₀ ht]
    obtain ⟨e,he,hem,hmin⟩ := pointMinimum_attained (n:=n) hp (r:ℂ)
    have h := hmin d hd
    rw [hem,←hratio1] at h
    convert h using 1
    unfold boundaryRootRatio d
    rw [coeffMoment_smul,coeffMoment_eq_boundaryMoment,hcR,boundaryRootReplacement_moment,norm_inv,
      Real.inv_rpow (norm_nonneg _),div_eq_mul_inv,mul_comm]
  have hder := boundaryRootRatio_deriv_pos hp hr0 hr1 hb Q hQr hM
  rw [hlocal.deriv_eq_zero] at hder
  exact (lt_irrefl (0:ℝ)) hder

theorem actual_disk_minimizer_closed_rootfree {n : ℕ} {p r : ℝ}
    (hp : 0<p) (hr0 : 0<r) (hr1 : r<1)
    (a : CircleCoeff n) (ha : coeffEval a (r:ℂ)=1)
    (hm : coeffMoment p a=pointMinimum n p (r:ℂ)) :
    ∀ b : ℂ,‖b‖≤1→¬(coeffPolynomial a).IsRoot b := by
  intro b hb
  rcases lt_or_eq_of_le hb with hlt|he
  · exact actual_disk_minimizer_no_interior_roots hp hr0 hr1 a ha hm b hlt
  · exact actual_disk_minimizer_no_boundary_root hp hr0 hr1 a ha hm b he

end R552
