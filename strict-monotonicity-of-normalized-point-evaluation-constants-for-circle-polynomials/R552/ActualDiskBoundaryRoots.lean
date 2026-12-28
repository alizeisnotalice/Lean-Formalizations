module
public import R552.ActualBoundaryRootDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def interiorFactorSq (z : ℂ) (t : ℝ) : ℝ := 1+t^2*‖z‖^2-2*t*z.re

theorem interiorFactorSq_eq (z : ℂ) (t : ℝ) :
    interiorFactorSq z t=‖1-(t:ℂ)*z‖^2 := by
  unfold interiorFactorSq
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem interiorFactor_rpow_deriv_one {p : ℝ} {z : ℂ} (hz : ‖z‖<1) :
    HasDerivAt (fun t : ℝ => ‖1-(t:ℂ)*z‖^p)
      (p*(‖z‖^2-z.re)*‖1-z‖^(p-2)) 1 := by
  have hpos : 0<‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => by simp [←he] at hz))
  have hpoly : HasDerivAt (interiorFactorSq z) (2*‖z‖^2-2*z.re) 1 := by
    have hp2 : HasDerivAt (fun t:ℝ=>t^2) 2 1 := by
      convert (hasDerivAt_id (1:ℝ)).pow 2 using 1 <;> (try funext t) <;> simp [Pi.pow_apply]
    have hp3 : HasDerivAt (fun t:ℝ=>2*t*z.re) (2*z.re) 1 := by
      simpa using (((hasDerivAt_id (1:ℝ)).const_mul 2).mul_const z.re)
    unfold interiorFactorSq
    convert ((hasDerivAt_const (1:ℝ) (1:ℝ)).add (hp2.mul_const (‖z‖^2))).sub hp3 using 1 <;> ring
  have hSq : 0 < interiorFactorSq z 1 := by rw [interiorFactorSq_eq]; simpa using sq_pos_of_pos hpos
  have hD := (Real.hasDerivAt_rpow_const (p:=p/2) (Or.inl hSq.ne')).comp 1 hpoly
  have he (t : ℝ) : (interiorFactorSq z t)^(p/2)=‖1-(t:ℂ)*z‖^p := by
    rw [interiorFactorSq_eq,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  have hh := hD.congr_of_eventuallyEq (Eventually.of_forall fun t=>(he t).symm)
  rw [interiorFactorSq_eq,Complex.ofReal_one,one_mul] at hh
  have he2 : (‖1-z‖^2)^(p/2-1)=‖1-z‖^(p-2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [he2] at hh
  convert hh using 1 <;> ring

def boundaryRootReplacement (b : ℂ) (Q : Polynomial ℂ) (t : ℝ) : Polynomial ℂ :=
    (1-C ((t:ℂ)*conj b)*X)*Q

theorem boundaryRootReplacement_eval (b : ℂ) (Q : Polynomial ℂ) (t : ℝ) (z : ℂ) :
    (boundaryRootReplacement b Q t).eval z=(1-(t:ℂ)*conj b*z)*Q.eval z := by
  simp [boundaryRootReplacement]

theorem boundaryRootReplacement_moment (p : ℝ) (b : ℂ) (Q : Polynomial ℂ) (t : ℝ) :
    boundaryMoment p (boundaryRootReplacement b Q t)=boundaryRootObjective p b Q t := by
  unfold boundaryMoment boundaryRootObjective
  congr 1
  funext x
  rw [boundaryRootReplacement_eval,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem boundaryRootReplacement_degree {n : ℕ} {Q : Polynomial ℂ}
    (hQ : 1+Q.natDegree≤n) (b : ℂ) (t : ℝ) :
    (boundaryRootReplacement b Q t).natDegree≤n := by
  apply (natDegree_mul_le_of_le _ le_rfl).trans hQ
  have hD : (C ((t:ℂ)*conj b)*X).natDegree≤1 := natDegree_mul_le.trans (by simp only [natDegree_C,natDegree_X,zero_add]; exact le_rfl)
  exact (natDegree_sub_le _ _).trans (max_le (by simp) hD)

def boundaryRootRatio (p : ℝ) (b : ℂ) (Q : Polynomial ℂ) (r t : ℝ) : ℝ :=
  boundaryRootObjective p b Q t /
    ‖(boundaryRootReplacement b Q t).eval (r:ℂ)‖^p

theorem boundaryRootRatio_deriv_pos {p r : ℝ} (hp : 0<p) (hr0 : 0<r) (hr1 : r<1)
    {b : ℂ} (hb : ‖b‖=1) (Q : Polynomial ℂ)
    (hq : Q.eval (r:ℂ)≠0) (hM : 0<boundaryRootObjective p b Q 1) :
    0<deriv (boundaryRootRatio p b Q r) 1 := by
  let z := conj b*(r:ℂ)
  let c := ‖Q.eval (r:ℂ)‖^p
  have hz : ‖z‖=r := by simp [z,norm_mul,Complex.norm_conj,hb,Complex.norm_real,abs_of_pos hr0]
  have hzpos : 0<‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by rw [←h,norm_one] at hz; linarith))
  have hc : 0<c := Real.rpow_pos_of_pos (norm_pos_iff.mpr hq) _
  have he (t : ℝ) : ‖(boundaryRootReplacement b Q t).eval (r:ℂ)‖^p=‖1-(t:ℂ)*z‖^p*c := by
    rw [boundaryRootReplacement_eval,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    simp [z,c,mul_assoc]
  have hd := (interiorFactor_rpow_deriv_one (p:=p) (show ‖z‖<1 by rw [hz]; exact hr1)).mul_const c
  have hf := boundaryRootObjective_deriv hp hb Q
  have hden : ‖1-z‖^p*c≠0 := (mul_pos (Real.rpow_pos_of_pos hzpos _) hc).ne'
  have H := hf.div hd (by simpa using hden)
  have H' : HasDerivAt (boundaryRootRatio p b Q r)
      (((p/2)*boundaryRootObjective p b Q 1*(‖1-z‖^p*c)-
        boundaryRootObjective p b Q 1*(p*(‖z‖^2-z.re)*‖1-z‖^(p-2)*c))/
        (‖1-z‖^p*c)^2) 1 := by
    have heq : boundaryRootRatio p b Q r =ᶠ[𝓝 1] (boundaryRootObjective p b Q / fun t:ℝ=>‖1-(t:ℂ)*z‖^p*c) := by
      filter_upwards with t
      change boundaryRootObjective p b Q t / ‖(boundaryRootReplacement b Q t).eval (r:ℂ)‖^p = _
      rw [he]
      rfl
    simpa using H.congr_of_eventuallyEq heq
  rw [H'.deriv]
  apply div_pos _ (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hzpos _) hc))
  have hpow : ‖1-z‖^(p-2)*‖1-z‖^2=‖1-z‖^p := by
    rw [←Real.rpow_natCast,←Real.rpow_add hzpos]
    congr 1
    norm_num
  rw [←hpow]
  have hs : ‖1-z‖^2=1+‖z‖^2-2*z.re := by simpa [interiorFactorSq] using (interiorFactorSq_eq z 1).symm
  have heq : ‖1-z‖^2/2-(‖z‖^2-z.re)=(1-r^2)/2 := by rw [hs,hz]; ring
  calc
    _=p*boundaryRootObjective p b Q 1*‖1-z‖^(p-2)*c*(‖1-z‖^2/2-(‖z‖^2-z.re)) := by ring
    _=p*boundaryRootObjective p b Q 1*‖1-z‖^(p-2)*c*((1-r^2)/2) := by rw [heq]
    _>0 := by
      have h : 0<1-r^2 := by nlinarith
      positivity

end R552
