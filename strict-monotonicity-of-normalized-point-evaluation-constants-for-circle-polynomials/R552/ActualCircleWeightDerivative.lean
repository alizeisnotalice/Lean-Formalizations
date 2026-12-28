module
public import R552.ActualToothRootZeros
public import R552.ActualCircleMomentIdentity
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

theorem toothKernel_unit_conj {z s : ℂ} (hz : ‖z‖=1) (hs : ‖s‖=1) :
    conj (toothKernel s z)=-toothKernel s z := by
  by_cases h : z=s
  · simp [toothKernel,h]
  have hz0 : z≠0 := fun h => by simp [h] at hz
  have hs0 : s≠0 := fun h => by simp [h] at hs
  unfold toothKernel
  rw [map_div₀,map_add,map_sub,unit_conj_inv hz,unit_conj_inv hs]
  field_simp [hz0,hs0,sub_ne_zero.mpr h]
  ring

theorem toothKernel_unit_re {z s : ℂ} (hz : ‖z‖=1) (hs : ‖s‖=1) :
    (toothKernel s z).re=0 := by
  have h := congrArg Complex.re (toothKernel_unit_conj hz hs)
  simp only [Complex.conj_re,Complex.neg_re] at h
  linarith

theorem actual_extremal_log_deriv_sum {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hz : (extremalPolynomial n p).eval z≠0) :
    z*(extremalPolynomial n p).derivative.eval z/(extremalPolynomial n p).eval z=
      (n:ℂ)/2+(1/2:ℂ)*∑ w∈(extremalPolynomial n p).roots.toFinset,toothKernel w z := by
  let P := extremalPolynomial n p
  let S := P.roots.toFinset
  have hcard : S.card=n := by
    rw [show S=P.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  have hsum := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz
  have hmain : z*P.derivative.eval z/P.eval z=∑ w∈S,z/(z-w) := by
    rw [mul_div_assoc,hsum]
    have hm : (∑ t∈S,1/(z-t))=(P.roots.map fun t => 1/(z-t)).sum := by
      rw [Finset.sum_eq_multiset_sum,show S=P.roots.toFinset from rfl,Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (actual_extremal_roots_nodup n p)]
    rw [←hm,Finset.mul_sum]
    simp only [mul_one_div]
  change z*P.derivative.eval z/P.eval z=(n:ℂ)/2+(1/2:ℂ)*∑ w∈S,toothKernel w z
  rw [hmain]
  have he (w : ℂ) (hw : w∈S) : z/(z-w)=(1:ℂ)/2+(1/2:ℂ)*toothKernel w z := by
    have hw0 : z≠w := by
      intro h
      have hr := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp (by simpa [S] using hw)
      exact hz (h ▸ hr)
    unfold toothKernel
    field_simp [sub_ne_zero.mpr hw0]
    ring
  rw [Finset.sum_congr rfl he]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] <;> simp [hcard,nsmul_eq_mul] <;> ring

theorem actual_extremal_angular_deriv_complex {n : ℕ} (p : StrictExponent) (t : ℝ) :
    let P := extremalPolynomial n p
    let z := Complex.exp ((t:ℂ)*Complex.I)
    let v := powerVariation p (P.eval z) (Complex.I*z*P.derivative.eval z)
    (v:ℂ)=Complex.I*((p:ℝ):ℂ)/2*(angularPower p P t:ℂ)*
      ∑ w∈P.roots.toFinset,toothKernel w z := by
  dsimp
  let P := extremalPolynomial n p
  let z := Complex.exp ((t:ℂ)*Complex.I)
  let f := P.eval z
  let v := Complex.I*z*P.derivative.eval z
  have hp : 0<(p:ℝ) := by linarith [p.2]
  have hz : ‖z‖=1 := by simp [z,Complex.norm_exp]
  let S := ∑ w∈P.roots.toFinset,toothKernel w z
  change ((powerVariation p f v:ℝ):ℂ)=Complex.I*((p:ℝ):ℂ)/2*((‖f‖^(p:ℝ):ℝ):ℂ)*S
  by_cases hf : f=0
  · simp [powerVariation,hf,Real.zero_rpow hp.ne']
  have hsum := actual_extremal_log_deriv_sum p (show P.eval z≠0 from hf)
  change z*P.derivative.eval z/P.eval z=(n:ℂ)/2+(1/2:ℂ)*S at hsum
  have hSr : S.re=0 := by
    unfold S
    rw [Complex.re_sum]
    apply Finset.sum_eq_zero
    intro w hw
    exact toothKernel_unit_re hz (actual_extremal_root_property p (by simpa using hw)).1
  have hv : v/f=Complex.I*((n:ℂ)/2+(1/2:ℂ)*S) := by
    unfold v f
    rw [mul_assoc,mul_div_assoc,hsum]
  have hCV := complexVariation_eq_ratio hp f v
  have hCVr := congrArg Complex.re hCV
  rw [complexVariation_re hp.ne',hv] at hCVr
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply,hSr,v,f,angularPower,z] at hCVr ⊢
    field_simp [hp.ne'] at hCVr
    linarith
  · simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply,hSr]

end R552
