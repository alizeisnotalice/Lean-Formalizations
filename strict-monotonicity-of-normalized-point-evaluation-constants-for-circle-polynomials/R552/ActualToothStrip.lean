module
public import R552.ActualToothMapSymmetry
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothMap_horizontal_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {y : ℝ} (hy : 0<y) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (actualToothMap n p ((t:ℂ)+(y:ℂ)*Complex.I)).re)
      ((diskToothHerglotz n p (periodicExp ((x:ℂ)+(y:ℂ)*Complex.I)))⁻¹).re x := by
  have hz : (x:ℂ)+(y:ℂ)*Complex.I∈upperHalfPlane := by simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hy
  have h := ((actualToothMap_derivative hn p hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
    ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).add_const ((y:ℂ)*Complex.I))
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
    Complex.ofRealCLM_apply,Complex.reCLM_apply,Complex.ofReal_one,one_mul] at H
  exact H

theorem actual_toothMap_horizontal_strictMono {n : ℕ} (hn : 0<n) (p : StrictExponent) {y : ℝ} (hy : 0<y) :
    StrictMono (fun t : ℝ => (actualToothMap n p ((t:ℂ)+(y:ℂ)*Complex.I)).re) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(actual_toothMap_horizontal_derivative hn p hy t).deriv,Complex.inv_re]
  have hz : (t:ℂ)+(y:ℂ)*Complex.I∈upperHalfPlane := by simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hy
  have H := diskToothG_positive_im (n:=n) p (periodicExp_norm_lt hz)
  have hp : 0<(diskToothHerglotz n p (periodicExp ((t:ℂ)+(y:ℂ)*Complex.I))).re := by
    simpa [diskToothG,Complex.mul_im] using H
  exact div_pos hp (Complex.normSq_pos.mpr (by intro h; rw [h,Complex.zero_re] at hp; linarith))

theorem actualToothMap_vertical_strip_iff {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ}
    (hz : z∈upperHalfPlane) :
    (0<z.re ∧ z.re<2*Real.pi) ↔ (0<(actualToothMap n p z).re ∧ (actualToothMap n p z).re<toothPeriod n p) := by
  let y := z.im
  have hy : 0<y := hz
  let f (t : ℝ) := (actualToothMap n p ((t:ℂ)+(y:ℂ)*Complex.I)).re
  have hm : StrictMono f := actual_toothMap_horizontal_strictMono hn p hy
  have h0 : f 0=0 := by simpa [f] using actualToothMap_axis (n:=n) p hy
  have hT : f (2*Real.pi)=toothPeriod n p := by
    unfold f
    rw [add_comm,actualToothMap_period,Complex.add_re,Complex.ofReal_re,actualToothMap_axis p hy]
    simp [toothPeriod,toothSlope]
  have hZ : (z.re:ℂ)+(y:ℂ)*Complex.I=z := by
    apply Complex.ext <;> simp [y,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [←hZ]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  change _ ↔ 0<f z.re ∧ f z.re<toothPeriod n p
  conv_rhs => rw [←h0,←hT,hm.lt_iff_lt,hm.lt_iff_lt]

theorem actual_tooth_axis_disjoint {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) (k : ℤ) :
    Real.pi≤|toothCenter p j.val+(k:ℝ)*toothPeriod n p| := by
  have hp : 0<(p:ℝ) := by linarith [p.2]
  have hj : (j.val:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hT := toothPeriod_pos n p
  by_cases hk : 0≤k
  · have hk' : (0:ℝ)≤k := by exact_mod_cast hk
    have H : Real.pi≤toothCenter p j.val+(k:ℝ)*toothPeriod n p := by
      unfold toothCenter
      nlinarith [mul_nonneg hk' hT.le,show 0≤Real.pi*p*j.val by positivity]
    exact H.trans (le_abs_self _)
  · have hk' : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    have H : toothCenter p j.val+(k:ℝ)*toothPeriod n p≤ -Real.pi := by
      have hmul := mul_le_mul_of_nonneg_right hk' hT.le
      unfold toothCenter toothPeriod toothSlope at *
      nlinarith [mul_le_mul_of_nonneg_left hj (show 0≤Real.pi*p by positivity)]
    have He := neg_le_neg H
    simpa only [neg_neg] using He.trans (neg_le_abs _)

theorem actualToothDomain_axis {n : ℕ} (p : StrictExponent) (y : ℝ) :
    (y:ℂ)*Complex.I∈actualToothDomain n p := by
  intro j k h
  have H := actual_tooth_axis_disjoint p j k
  have h' := h.1
  change |((y:ℂ)*Complex.I).re-(toothCenter p j.val+(k:ℝ)*toothPeriod n p)|<Real.pi/2 at h'
  have hzero : ((y:ℂ)*Complex.I).re=0 := by simp [Complex.mul_re]
  rw [hzero,zero_sub,abs_neg] at h'
  linarith [Real.pi_pos]

theorem actualToothInverse_axis {n : ℕ} (hn : 0<n) (p : StrictExponent) (y : ℝ) :
    (actualToothInverse n hn p ((y:ℂ)*Complex.I)).re=0 := by
  let w := (y:ℂ)*Complex.I
  let z := actualToothInverse n hn p w
  have h := actualToothInverse_right hn p (actualToothDomain_axis (n:=n) p y)
  have hz : -conj z∈upperHalfPlane := by
    change 0<(-conj z).im
    have hz0 : 0<z.im := h.1
    simpa using hz0
  have he : actualToothMap n p (-conj z)=w := by
    rw [actualToothMap_reflect p h.1,h.2]
    simp [w]
  have H := actualToothMap_injOn hn p hz h.1 (he.trans h.2.symm)
  have H' := congrArg Complex.re H
  simp [Complex.neg_re,Complex.conj_re] at H'
  change z.re=0
  linarith
end R552
