module
public import R552.ActualCircleRootProduct
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def extremalDensity (n : ℕ) (p : StrictExponent) (x : CirclePoint) : ℝ :=
    ‖coeffBoundary (normalizedExtremizer n p) x‖^(p:ℝ)

def extremalLogRootPotential (n : ℕ) (p : StrictExponent) (w : ℂ) : ℝ :=
    Real.log ‖1-w‖-
      (∫ x,extremalDensity n p x*Real.log ‖(AddCircle.toCircle x:ℂ)-w‖ ∂circleProbability)/
        circleMinimum n p

theorem actual_extremalDensity_integrable (n : ℕ) (p : StrictExponent) :
    Integrable (extremalDensity n p) circleProbability := by
  have hc : Continuous (extremalDensity n p) :=
    (coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)).norm.rpow_const
      (fun _ => Or.inr (by linarith [p.2]))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem actual_extremalDensity_integral (n : ℕ) (p : StrictExponent) :
    (∫ x,extremalDensity n p x ∂circleProbability)=circleMinimum n p :=
  normalizedExtremizer_minimum p

theorem actual_extremalLogRoot_integrable {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw : w∈(extremalPolynomial n p).roots.toFinset) :
    Integrable (fun x => extremalDensity n p x*Real.log ‖(AddCircle.toCircle x:ℂ)-w‖) circleProbability := by
  have hroot := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp (by simpa using hw)
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  let z (x : CirclePoint) : ℂ := AddCircle.toCircle x
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have he (x : CirclePoint) :
      extremalDensity n p x*Real.log ‖z x-w‖=
        ‖Q.eval (z x)‖^(p:ℝ)*powerEntropy ‖z x-w‖ p := by
    unfold extremalDensity coeffBoundary
    rw [←coeffPolynomial_eval,show coeffPolynomial (normalizedExtremizer n p)=extremalPolynomial n p from rfl,hQ]
    simp only [eval_mul,eval_sub,eval_X,eval_C,norm_mul,powerEntropy]
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    ring
  have hcont : Continuous (fun x => ‖Q.eval (z x)‖^(p:ℝ)*powerEntropy ‖z x-w‖ p) :=
    ((Q.continuous.comp hz).norm.rpow_const (fun _ => Or.inr (by linarith [p.2]))).mul
      (powerEntropy_joint_continuous.comp ((hz.sub continuous_const).nnnorm.prodMk
        (continuous_const : Continuous (fun _ : CirclePoint => (⟨(p:ℝ),by linarith [p.2]⟩ : PositiveExponent)))))
  exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
    (ae_of_all _ fun x => (he x).symm)

theorem actual_extremalEntropy_point {n : ℕ} (p : StrictExponent) (x : CirclePoint) :
    powerEntropy ‖coeffBoundary (normalizedExtremizer n p) x‖ p =
      ∑ w∈(extremalPolynomial n p).roots.toFinset,
        extremalDensity n p x*(Real.log ‖(AddCircle.toCircle x:ℂ)-w‖-Real.log ‖1-w‖) := by
  let z : ℂ := AddCircle.toCircle x
  let P := extremalPolynomial n p
  let S := P.roots.toFinset
  have he : coeffBoundary (normalizedExtremizer n p) x=P.eval z := by
    exact (coeffPolynomial_eval _ _).symm
  unfold extremalDensity powerEntropy
  rw [he]
  by_cases h : P.eval z=0
  · simp [h,Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]
  rw [←Finset.mul_sum]
  congr 1
  have hprod := actual_extremal_root_product n p z
  change P.eval z=∏ w∈S,(z-w)/(1-w) at hprod
  have hden (w : ℂ) (hw : w∈S) : ‖1-w‖≠0 := by
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (actual_extremal_root_property p (by simpa [S] using hw)).2.symm)
  have hnum (w : ℂ) (hw : w∈S) : ‖z-w‖≠0 := by
    intro hh
    have heq := sub_eq_zero.mp (norm_eq_zero.mp hh)
    have hr := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp (by simpa [S] using hw)
    exact h (heq ▸ hr)
  rw [hprod,norm_prod,Real.log_prod]
  · apply Finset.sum_congr rfl
    intro w hw
    rw [norm_div,Real.log_div (hnum w hw) (hden w hw)]
  · intro w hw
    rw [norm_div]
    exact div_ne_zero (hnum w hw) (hden w hw)

theorem actual_root_entropy_sum (n : ℕ) (p : StrictExponent) :
    coeffEntropy p (normalizedExtremizer n p)=
      -circleMinimum n p*∑ w∈(extremalPolynomial n p).roots.toFinset,extremalLogRootPotential n p w := by
  let S := (extremalPolynomial n p).roots.toFinset
  have hM : 0<circleMinimum n p := inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))
  unfold coeffEntropy
  simp_rw [actual_extremalEntropy_point]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    have hi := actual_extremalLogRoot_integrable p hw
    simp_rw [mul_sub]
    rw [integral_sub hi ((actual_extremalDensity_integrable n p).mul_const _),integral_mul_const,
      actual_extremalDensity_integral]
    unfold extremalLogRootPotential
    field_simp
    ring
  · intro w hw
    simp_rw [mul_sub]
    exact (actual_extremalLogRoot_integrable p hw).sub
      ((actual_extremalDensity_integrable n p).mul_const _)

theorem actual_root_log_derivative (n : ℕ) {p : ℝ} (hp : 1<p) :
    HasDerivAt (fun q => Real.log (denominator (n:ℝ) (circleMinimum n) q))
      ((n:ℝ)/(2*(1+(n:ℝ)*p/2))-
        ∑ w∈(extremalPolynomial n ⟨p,hp⟩).roots.toFinset,extremalLogRootPotential n ⟨p,hp⟩ w) p := by
  have hM : 0<circleMinimum n p := inv_pos.mpr (circleEvaluation_positive (by linarith))
  have hb : 0<1+(n:ℝ)*p/2 := by positivity
  have hd := (hasDerivAt_denominator (n:=(n:ℝ)) (actual_circle_minimum_derivative (n:=n) hp)).log
    (mul_pos hb hM).ne'
  rw [actual_root_entropy_sum n ⟨p,hp⟩] at hd
  convert hd using 1
  unfold denominator
  field_simp
  ring

end R552
