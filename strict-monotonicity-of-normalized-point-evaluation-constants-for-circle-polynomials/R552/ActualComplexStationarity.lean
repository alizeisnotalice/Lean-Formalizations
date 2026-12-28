module
public import R552.ActualRootEntropy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

def complexVariation (p : ℝ) (x v : ℂ) : ℂ :=
    (‖x‖^(p-2):ℝ)*conj x*v

theorem complexVariation_re {p : ℝ} (hp : p≠0) (x v : ℂ) :
    (complexVariation p x v).re=powerVariation p x v/p := by
  unfold complexVariation powerVariation
  rw [Complex.inner]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im]
  field_simp
  ring

theorem complexVariation_im {p : ℝ} (hp : p≠0) (x v : ℂ) :
    (complexVariation p x v).im= -powerVariation p x (Complex.I*v)/p := by
  unfold complexVariation powerVariation
  rw [Complex.inner]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im,Complex.I_re,Complex.I_im]
  field_simp
  ring

theorem complexVariation_continuous {p : ℝ} (hp : 1<p) :
    Continuous (fun q : ℂ × ℂ => complexVariation p q.1 q.2) := by
  have h (x v : ℂ) : complexVariation p x v=
      (powerVariation p x v/p:ℝ)+(-powerVariation p x (Complex.I*v)/p:ℝ)*Complex.I := by
    apply Complex.ext
    · rw [complexVariation_re (by linarith)]
      simp
    · rw [complexVariation_im (by linarith)]
      simp
  simp_rw [h]
  exact (Complex.continuous_ofReal.comp ((powerVariation_continuous hp).div_const _)).add
    ((Complex.continuous_ofReal.comp (((powerVariation_continuous hp).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).neg.div_const _)).mul continuous_const)

theorem complexVariation_eq_ratio {p : ℝ} (hp : 0<p) (x v : ℂ) :
    complexVariation p x v=(‖x‖^p:ℝ)*(v/x) := by
  by_cases hx : x=0
  · simp [hx,complexVariation]
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hnorm : x*conj x=(‖x‖^2:ℝ) := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hpow : ‖x‖^(p-2)*‖x‖^2=‖x‖^p := by
    rw [←Real.rpow_natCast,←Real.rpow_add hn]
    congr 1
    norm_num
  unfold complexVariation
  have H : ((‖x‖^(p-2):ℝ):ℂ)*((‖x‖^2:ℝ):ℂ)=((‖x‖^p:ℝ):ℂ) := by exact_mod_cast hpow
  field_simp [hx]
  rw [←H,←hnorm]
  ring

theorem actual_complex_point_stationarity {n : ℕ} {p : ℝ} (hp : 1<p) {z : ℂ}
    (a b : CircleCoeff n) (ha : coeffEval a z=1) (hb : coeffEval b z=0)
    (hm : coeffMoment p a=pointMinimum n p z) :
    (∫ t,complexVariation p (coeffBoundary a t) (coeffBoundary b t) ∂circleProbability)=0 := by
  let f (t : CirclePoint) := complexVariation p (coeffBoundary a t) (coeffBoundary b t)
  have hc (c : CircleCoeff n) : Continuous (coeffBoundary c) :=
    coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)
  have hf : Integrable f circleProbability :=
    ((complexVariation_continuous hp).comp ((hc a).prodMk (hc b))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hreal := actual_point_stationarity hp a b ha hb hm
  have himag := actual_point_stationarity hp a (Complex.I • b) ha
    (by rw [coeffEval_smul,hb,mul_zero]) hm
  change (∫ t,f t ∂circleProbability)=0
  apply Complex.ext
  · change RCLike.re (∫ t,f t ∂circleProbability) = 0
    rw [←integral_re hf]
    change (∫ t,(f t).re ∂circleProbability)=0
    simp_rw [f,complexVariation_re (show p≠0 by linarith)]
    rw [integral_div,hreal,zero_div]
  · change RCLike.im (∫ t,f t ∂circleProbability) = 0
    rw [←integral_im hf]
    change (∫ t,(f t).im ∂circleProbability)=0
    simp_rw [f,complexVariation_im (show p≠0 by linarith)]
    rw [integral_div,integral_neg]
    have he (t : CirclePoint) : coeffBoundary (Complex.I • b) t=Complex.I*coeffBoundary b t :=
      coeffEval_smul b Complex.I _
    simp_rw [he] at himag
    rw [himag,neg_zero,zero_div]

theorem actual_polynomial_ratio_stationarity {n : ℕ} {p : ℝ} (hp : 1<p)
    (a : CircleCoeff n) (B : Polynomial ℂ) (hB : B.natDegree≤n) {z : ℂ}
    (ha : coeffEval a z=1) (hb : B.eval z=0)
    (hm : coeffMoment p a=pointMinimum n p z) :
    (∫ t : CirclePoint,(‖coeffBoundary a t‖^p:ℝ)*
      (B.eval (AddCircle.toCircle t:ℂ)/coeffBoundary a t) ∂circleProbability)=0 := by
  let b : CircleCoeff n := fun i => B.coeff i
  have hB' : coeffPolynomial b=B := coeffPolynomial_recover B hB
  have hBz : coeffEval b z=0 := by rw [←coeffPolynomial_eval,hB',hb]
  have he (t : CirclePoint) : coeffBoundary b t=B.eval (AddCircle.toCircle t:ℂ) := by
    rw [coeffBoundary,←coeffPolynomial_eval,hB']
  have hs := actual_complex_point_stationarity hp a b ha hBz hm
  simp_rw [complexVariation_eq_ratio (by linarith : 0<p),he] at hs
  exact hs

end R552
