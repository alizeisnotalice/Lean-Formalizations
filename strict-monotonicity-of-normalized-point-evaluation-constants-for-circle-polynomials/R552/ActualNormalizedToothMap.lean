module
public import R552.ActualToothConformalDerivative
public import R552.ActualToothFullRootLimit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothDenominatorProduct (n : ℕ) (p : StrictExponent) : ℝ :=
    ∏ s∈(extremalPolynomial n p).roots.toFinset,‖1-s‖^(p:ℝ)

def toothNormalization (n : ℕ) (p : StrictExponent) : ℝ :=
    2*circleMinimum n p*toothDenominatorProduct n p

def actualToothMap (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
    periodicToothPrimitive n p z-Complex.I*(Real.log (toothNormalization n p):ℂ)

theorem toothDenominatorProduct_pos (n : ℕ) (p : StrictExponent) : 0<toothDenominatorProduct n p := by
  unfold toothDenominatorProduct
  apply Finset.prod_pos
  intro s hs
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (actual_extremal_root_property p (by simpa using hs)).2.symm)) _

theorem toothNormalization_pos (n : ℕ) (p : StrictExponent) : 0<toothNormalization n p := by
  unfold toothNormalization
  exact mul_pos (mul_pos (by norm_num) (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))))
    (toothDenominatorProduct_pos n p)

theorem actualToothMap_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ}
    (hz : z∈upperHalfPlane) : HasDerivAt (actualToothMap n p)
      (diskToothHerglotz n p (periodicExp z))⁻¹ z :=
  (periodicToothPrimitive_derivative hn p hz).sub_const _

theorem actualToothMap_injOn {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    InjOn (actualToothMap n p) upperHalfPlane := by
  intro x hx y hy h
  apply periodicToothPrimitive_injOn hn p hx hy
  unfold actualToothMap at h
  linear_combination h

theorem periodicExp_period (z : ℂ) : periodicExp (z+((2*Real.pi:ℝ):ℂ))=periodicExp z := by
  unfold periodicExp
  rw [add_mul,Complex.exp_add,show ((2*Real.pi:ℝ):ℂ)*Complex.I=2*Real.pi*Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I,mul_one]

theorem actualToothMap_period (n : ℕ) (p : StrictExponent) (z : ℂ) :
    actualToothMap n p (z+((2*Real.pi:ℝ):ℂ))=actualToothMap n p z+
      ((2*Real.pi*(1+(n:ℝ)*p/2):ℝ):ℂ) := by
  unfold actualToothMap periodicToothPrimitive periodicRootLog
  rw [periodicExp_period]
  push_cast
  ring

def toothEffectiveMagnitude (n : ℕ) (p : StrictExponent) (w : ℂ) : ℝ :=
    ‖1-w‖^2*(∏ s∈(extremalPolynomial n p).roots.toFinset,‖1-w/s‖^(p:ℝ))/‖diskToothHerglotz n p w‖

theorem toothEffectiveMagnitude_pos {n : ℕ} (p : StrictExponent) {w : ℂ} (hw : ‖w‖<1) :
    0<toothEffectiveMagnitude n p w := by
  have h1 : w≠1 := by intro h; rw [h,norm_one] at hw; linarith
  have hroot (s : ℂ) (hs : s∈(extremalPolynomial n p).roots.toFinset) : ‖1-w/s‖>0 := by
    have hu := (actual_extremal_root_property p (by simpa using hs)).1
    have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
    apply norm_pos_iff.mpr
    intro h
    have H : w/s=1 := (sub_eq_zero.mp h).symm
    rw [div_eq_iff hs0,one_mul] at H
    rw [H,hu] at hw; linarith
  have hH : 0<‖diskToothHerglotz n p w‖ := by
    have hp := diskToothG_positive_im (n:=n) p hw
    apply norm_pos_iff.mpr
    intro h; simp [diskToothG,h] at hp
  unfold toothEffectiveMagnitude
  exact div_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1.symm)))
    (Finset.prod_pos fun s hs => Real.rpow_pos_of_pos (hroot s hs) _)) hH

theorem actualToothMap_im {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    (actualToothMap n p z).im=(1+(n:ℝ)*p/2)*z.im+
      Real.log (toothEffectiveMagnitude n p (periodicExp z)/toothNormalization n p) := by
  let w := periodicExp z
  let S := (extremalPolynomial n p).roots.toFinset
  have hw : ‖w‖<1 := periodicExp_norm_lt hz
  have h1 : ‖1-w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => by rw [←h,norm_one] at hw; linarith))
  have hs (s : ℂ) (hs : s∈S) : ‖1-w/s‖≠0 := by
    have hu := (actual_extremal_root_property p (by simpa [S] using hs)).1
    have H : ‖w/s‖<1 := by rw [norm_div,hu,div_one]; exact hw
    intro h
    have he := (sub_eq_zero.mp (norm_eq_zero.mp h)).symm
    rw [he,norm_one] at H; linarith
  have hH : ‖diskToothHerglotz n p w‖≠0 := by
    have hp := diskToothG_positive_im (n:=n) p hw
    intro he
    simp [diskToothG,norm_eq_zero.mp he] at hp
  have hProd : (∏ s∈S,‖1-w/s‖^(p:ℝ))≠0 := Finset.prod_ne_zero_iff.mpr
    (fun s ht => (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (hs s ht).symm) _).ne')
  unfold actualToothMap periodicToothPrimitive periodicRootLog toothEffectiveMagnitude
  change _=(1+(n:ℝ)*p/2)*z.im+Real.log (‖1-w‖^2*(∏ s∈S,‖1-w/s‖^(p:ℝ))/‖diskToothHerglotz n p w‖/toothNormalization n p)
  rw [Real.log_div (div_ne_zero (mul_ne_zero (pow_ne_zero _ h1) hProd) hH) (toothNormalization_pos n p).ne',
    Real.log_div (mul_ne_zero (pow_ne_zero _ h1) hProd) hH,Real.log_mul (pow_ne_zero _ h1) hProd,Real.log_pow]
  rw [Real.log_prod (fun s ht => (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (hs s ht).symm) _).ne')]
  have he : (∑ s∈S,Real.log (‖1-w/s‖^(p:ℝ)))=(p:ℝ)*(∑ s∈S,Real.log ‖1-w/s‖) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s ht
    rw [Real.log_rpow (lt_of_le_of_ne (norm_nonneg _) (hs s ht).symm)]
  rw [he]
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.log_re,Complex.re_sum,Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.zero_re,
    Complex.zero_im,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Finset.mul_sum]
  simp only [w,S]
  norm_num
  ring

end R552
