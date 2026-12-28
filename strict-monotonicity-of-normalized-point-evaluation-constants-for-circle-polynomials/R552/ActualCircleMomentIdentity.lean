module
public import R552.ActualCircleRootStructure
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace Interval

/-- Polynomial variation inducing angular transport by the sine field. -/
def sineVariationPoly (n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
    X*(X*P.derivative-C (n:ℂ)*P)-P.derivative+C (n:ℂ)*P

theorem sineVariationPoly_degree {n : ℕ} (hn : 0<n) {P : Polynomial ℂ} (hP : P.natDegree≤n) :
    (sineVariationPoly n P).natDegree≤n := by
  have hsub : (X*P.derivative-C (n:ℂ)*P).natDegree≤n-1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have hk0 : k≠0 := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    by_cases he : j+1=n
    · have heC : (j:ℂ)+1=(n:ℂ) := by exact_mod_cast he
      rw [show j.succ=n by omega, heC]
      ring_nf
      rw [show 1+j=n by omega]
      ring
    · have hz : P.coeff (j+1)=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  have hmul : (X*(X*P.derivative-C (n:ℂ)*P)).natDegree≤n := by
    exact (natDegree_mul_le_of_le (show (X:Polynomial ℂ).natDegree≤1 by simp) hsub).trans (by omega)
  unfold sineVariationPoly
  have hder : P.derivative.natDegree≤n := (natDegree_derivative_le P).trans (by omega)
  have hconst : (C (n:ℂ)*P).natDegree≤n := by
    have H := natDegree_mul_le_of_le (show (C (n:ℂ)).natDegree≤0 by simp) hP
    simpa using H
  simpa only [max_self] using natDegree_add_le_of_le (natDegree_sub_le_of_le hmul hder) hconst

theorem sineVariationPoly_eval (n : ℕ) (P : Polynomial ℂ) (z : ℂ) :
    (sineVariationPoly n P).eval z=(z^2-1)*P.derivative.eval z+(n:ℂ)*(1-z)*P.eval z := by
  simp [sineVariationPoly]
  ring

theorem sineVariationPoly_eval_one (n : ℕ) (P : Polynomial ℂ) :
    (sineVariationPoly n P).eval 1=0 := by simp [sineVariationPoly_eval]

def angularPower (p : ℝ) (P : Polynomial ℂ) (t : ℝ) : ℝ :=
    ‖P.eval (Complex.exp ((t:ℂ)*Complex.I))‖^p

theorem angularPower_deriv {p : ℝ} (hp : 1<p) (P : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (angularPower p P)
      (powerVariation p (P.eval (Complex.exp ((t:ℂ)*Complex.I)))
        (Complex.I*Complex.exp ((t:ℂ)*Complex.I)*P.derivative.eval (Complex.exp ((t:ℂ)*Complex.I)))) t := by
  let z := Complex.exp ((t:ℂ)*Complex.I)
  have hlin : HasDerivAt (fun s : ℝ => (s:ℂ)*Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const Complex.I
  have hExp : HasDerivAt (fun s : ℝ => Complex.exp ((s:ℂ)*Complex.I)) (Complex.I*z) t := by
    have H := ((Complex.hasDerivAt_exp ((t:ℂ)*Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    simpa only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,z,Function.comp_def] using H
  have hPoly : HasDerivAt (fun s : ℝ => P.eval (Complex.exp ((s:ℂ)*Complex.I))) (Complex.I*z*P.derivative.eval z) t := by
    have H := ((P.hasDerivAt z).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hExp
    simpa only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,z,Function.comp_def] using H
  have H := (hasFDerivAt_norm_rpow (P.eval z) hp).comp_hasDerivAt t hPoly
  change HasDerivAt (angularPower p P) _ t at H
  simpa only [powerVariation, smul_apply, smul_eq_mul, innerSL_apply_apply, z] using H

theorem powerVariation_sine_algebra {p : ℝ} (hp : 1<p) (n : ℕ) (P : Polynomial ℂ) (t : ℝ) :
    let z := Complex.exp ((t:ℂ)*Complex.I)
    powerVariation p (P.eval z) ((sineVariationPoly n P).eval z)=
      2*Real.sin t*powerVariation p (P.eval z) (Complex.I*z*P.derivative.eval z)+
        (p*(n:ℝ))*(1-Real.cos t)*angularPower p P t := by
  dsimp
  let z := Complex.exp ((t:ℂ)*Complex.I)
  let f := P.eval z
  let v := Complex.I*z*P.derivative.eval z
  have hz : z^2-1=(2*Real.sin t:ℝ)*Complex.I*z := by
    have hunit : z*conj z=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
      simp [z,Complex.norm_exp]
    have hs : z-conj z=(2*Real.sin t:ℝ)*Complex.I := by
      apply Complex.ext <;> simp [z,Complex.exp_mul_I,Complex.mul_re,Complex.mul_im] <;> ring
    calc z^2-1=(z-conj z)*z := by linear_combination hunit
      _=_ := by rw [hs]
  have hre : z.re=Real.cos t := by simp [z,Complex.exp_mul_I,Complex.cos_ofReal_re]
  have h1 : (sineVariationPoly n P).eval z=(2*Real.sin t:ℝ) • v+(n:ℂ)*(1-z)*f := by
    rw [sineVariationPoly_eval,hz]
    simp [v,f,Complex.real_smul]
    ring
  have h2 : inner ℝ f ((n:ℂ)*(1-z)*f)= (n:ℝ)*(1-Real.cos t)*‖f‖^2 := by
    rw [Complex.inner]
    rw [show (n:ℂ)*(1-z)*f*conj f=(n:ℂ)*(1-z)*(f*conj f) by ring,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [←Complex.ofReal_pow,Complex.mul_re,hre]
  change powerVariation p f ((sineVariationPoly n P).eval z)=2*Real.sin t*powerVariation p f v+_
  rw [h1]
  unfold powerVariation angularPower
  rw [inner_add_right,inner_smul_right,h2]
  by_cases hf : f=0
  · change _ = _ + _ * ‖f‖^p
    simp [hf,Real.zero_rpow (show p≠0 by linarith)]
  · have hpow : ‖f‖^(p-2)*‖f‖^2=‖f‖^p := by
      rw [←Real.rpow_natCast,←Real.rpow_add (norm_pos_iff.mpr hf)]
      congr 1
      norm_num
    calc _=2*Real.sin t*(p*‖f‖^(p-2)*inner ℝ f v)+p*(n:ℝ)*(1-Real.cos t)*(‖f‖^(p-2)*‖f‖^2) := by ring
      _=_ := by rw [hpow]

end R552
