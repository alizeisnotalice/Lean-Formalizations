module
public import R552.ActualDiskInteriorRoots
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.NormPow
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem radialFactor_sq {z : ℂ} (hz : ‖z‖=1) (t : ℝ) :
    ‖1-(t:ℂ)*z‖^2=(1-t)^2+t*‖1-z‖^2 := by
  have h : z.re^2+z.im^2=1 := by
    have hh:=congrArg (fun q:ℝ=>q^2) hz
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hh
    nlinarith
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring_nf at h ⊢
  linear_combination (t^2-t)*h

theorem radialFactor_sq_expand {z : ℂ} (hz : ‖z‖=1) (t : ℝ) :
    ‖1-(t:ℂ)*z‖^2=1+t^2-2*t*z.re := by
  have h : z.re^2+z.im^2=1 := by
    have hh:=congrArg (fun q:ℝ=>q^2) hz
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hh
    nlinarith
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination t^2*h

theorem radialFactor_nonzero {z : ℂ} (hz : ‖z‖=1) (hz1 : z≠1) {t : ℝ} (ht : 0<t) :
    1-(t:ℂ)*z≠0 := by
  intro he
  have h := radialFactor_sq hz t
  rw [he,norm_zero,zero_pow (by norm_num : 2≠0)] at h
  have hpos : 0<t*‖1-z‖^2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)))
  nlinarith [sq_nonneg (1-t)]

def radialFactorDeriv (p : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
    p*(t-z.re)*‖1-(t:ℂ)*z‖^(p-2)

theorem radialFactor_hasDerivAt {p : ℝ} {z : ℂ} (hz : ‖z‖=1) (hz1 : z≠1)
    {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun s : ℝ => ‖1-(s:ℂ)*z‖^p) (radialFactorDeriv p z t) t := by
  have hpos : 0<‖1-(t:ℂ)*z‖ := norm_pos_iff.mpr (radialFactor_nonzero hz hz1 ht)
  have hpoly : HasDerivAt (fun s : ℝ => 1+s^2-2*s*z.re) (2*t-2*z.re) t := by
    have hp2 : HasDerivAt (fun s:ℝ=>s^2) (2*t) t := by
      convert (hasDerivAt_id t).pow 2 using 1
      · funext s; simp [Pi.pow_apply]
      · norm_num
    have hp3 : HasDerivAt (fun s:ℝ=>2*s*z.re) (2*z.re) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).mul_const z.re)
    convert ((hasDerivAt_const t 1).add hp2).sub hp3 using 1 <;> ring
  have hpp : 0<1+t^2-2*t*z.re := by rw [←radialFactor_sq_expand hz]; positivity
  have hD := (Real.hasDerivAt_rpow_const (p:=p/2) (x:=1+t^2-2*t*z.re) (Or.inl hpp.ne')).comp t hpoly
  have he (s : ℝ) : (1+s^2-2*s*z.re)^(p/2)=‖1-(s:ℂ)*z‖^p := by
    rw [←radialFactor_sq_expand hz,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  have hD' := hD.congr_of_eventuallyEq (Eventually.of_forall fun s => (he s).symm)
  rw [←radialFactor_sq_expand hz] at hD'
  have he2 : (‖1-(t:ℂ)*z‖^2)^(p/2-1)=‖1-(t:ℂ)*z‖^(p-2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [he2] at hD'
  convert hD' using 1 <;> unfold radialFactorDeriv <;> ring

theorem radialFactor_deriv_one {p : ℝ} {z : ℂ} (hz : ‖z‖=1) (hz1 : z≠1) :
    radialFactorDeriv p z 1=(p/2)*‖1-z‖^p := by
  have hn : 0<‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
  have hs := radialFactor_sq_expand hz 1
  simp only [Complex.ofReal_one,one_mul] at hs
  have he : 1-z.re=‖1-z‖^2/2 := by nlinarith
  unfold radialFactorDeriv
  rw [Complex.ofReal_one,one_mul,he,div_eq_mul_inv,←Real.rpow_natCast]
  calc _=(p/2)*(‖1-z‖^((2:ℕ):ℝ)*‖1-z‖^(p-2)) := by ring
    _=_ := by rw [←Real.rpow_add hn]; congr 2; norm_num

theorem radialFactor_deriv_abs_bound {p : ℝ} (hp : 0<p) {z : ℂ} (hz : ‖z‖=1)
    (hz1 : z≠1) {t : ℝ} (ht : 0<t) :
    |radialFactorDeriv p z t|≤p*‖1-(t:ℂ)*z‖^(p-1) := by
  have htpos : 0<‖1-(t:ℂ)*z‖ := norm_pos_iff.mpr (radialFactor_nonzero hz hz1 ht)
  have hsq : (t-z.re)^2≤‖1-(t:ℂ)*z‖^2 := by
    rw [radialFactor_sq_expand hz]
    have hunit : z.re^2+z.im^2=1 := by
      have hh:=congrArg (fun q:ℝ=>q^2) hz
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hh
      nlinarith
    nlinarith [sq_nonneg z.im]
  have hle : |t-z.re|≤‖1-(t:ℂ)*z‖ := by
    by_contra! h
    have hh := mul_self_lt_mul_self (norm_nonneg _) h
    rw [abs_mul_abs_self] at hh
    nlinarith
  unfold radialFactorDeriv
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle hp.le) (Real.rpow_nonneg (norm_nonneg _) _))
  apply le_of_eq
  calc _=p*(‖1-(t:ℂ)*z‖^(1:ℝ)*‖1-(t:ℂ)*z‖^(p-2)) := by rw [Real.rpow_one]; ring
    _=_ := by rw [←Real.rpow_add htpos,show (1:ℝ)+(p-2)=p-1 by ring]

end R552
