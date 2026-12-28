module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Parseval for complex polynomials with probability arclength, and sharp
point evaluation at exponent two.
-/

noncomputable section

open scoped ComplexConjugate ENNReal BigOperators
open MeasureTheory

namespace R552

variable {T : ℝ} [Fact (0 < T)]

abbrev CircleL2 (T : ℝ) [Fact (0 < T)] := Lp ℂ 2 (@AddCircle.haarAddCircle T _)

def circlePolynomial (n : ℕ) (a : Fin (n + 1) → ℂ) : CircleL2 T :=
  ∑ j : Fin (n + 1), a j • @AddCircle.fourierLp T _ 2 _ (j : ℤ)

def coefficientEnergy {n : ℕ} (a : Fin (n + 1) → ℂ) : ℝ :=
  ∑ j : Fin (n + 1), ‖a j‖ ^ 2

theorem circlePolynomial_parseval (n : ℕ) (a : Fin (n + 1) → ℂ) :
    ‖circlePolynomial (T := T) n a‖ ^ 2 = coefficientEnergy a := by
  let v : Fin (n + 1) → CircleL2 T := fun j => @AddCircle.fourierLp T _ 2 _ (j : ℤ)
  have hinj : Function.Injective (fun j : Fin (n + 1) => (j : ℤ)) := by
    intro i j hij
    apply Fin.ext
    change (i:ℤ)=(j:ℤ) at hij
    exact_mod_cast hij
  have hv : Orthonormal ℂ v := AddCircle.orthonormal_fourier.comp _ hinj
  rw [circlePolynomial, coefficientEnergy, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ (∑ j, a j • v j) (∑ j, a j • v j)).re = _
  rw [hv.inner_sum a a Finset.univ, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem fourier_nat (k : ℕ) (x : AddCircle T) :
    AddCircle.fourier (k : ℤ) x = (AddCircle.toCircle x : ℂ) ^ k := by
  induction k with
  | zero => simpa only [Nat.cast_zero, pow_zero] using (AddCircle.fourier_zero (x := x))
  | succ k ih =>
      rw [Nat.cast_succ, AddCircle.fourier_add, ih, AddCircle.fourier_one, pow_succ]

/-- The polynomial's boundary values on the circle, in its period-`T` parametrization. -/
def boundaryValues (P : Polynomial ℂ) : C(AddCircle T, ℂ) where
  toFun x := P.eval (AddCircle.toCircle x : ℂ)
  continuous_toFun := P.continuous.comp
    (continuous_induced_dom.comp AddCircle.continuous_toCircle)

private theorem boundaryValues_eq_sum {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n) :
    boundaryValues (T := T) P = ∑ j : Fin (n + 1), P.coeff j • AddCircle.fourier (j : ℤ) := by
  ext x
  let E : C(AddCircle T,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  change P.eval (AddCircle.toCircle x : ℂ) = E (∑ j : Fin (n + 1), P.coeff j • AddCircle.fourier (j : ℤ))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change P.coeff j * (AddCircle.toCircle x : ℂ) ^ (j : ℕ) = P.coeff j * AddCircle.fourier (j : ℤ) x
  rw [fourier_nat]

/-- The probability-arclength integral of the squared modulus of a complex polynomial. -/
def boundaryEnergy (P : Polynomial ℂ) : ℝ :=
  ∫ x : AddCircle (2 * Real.pi), ‖P.eval (AddCircle.toCircle x : ℂ)‖ ^ 2
    ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩)

theorem polynomial_parseval {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n) :
    boundaryEnergy P = coefficientEnergy (fun j : Fin (n + 1) => P.coeff j) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let μ := @AddCircle.haarAddCircle (2 * Real.pi) _
  let f := boundaryValues (T := 2 * Real.pi) P
  have hLp : ContinuousMap.toLp 2 μ ℂ f =
      circlePolynomial (T := 2 * Real.pi) n (fun j => P.coeff j) := by
    change ContinuousMap.toLp 2 μ ℂ (boundaryValues P) = _
    rw [boundaryValues_eq_sum hP, map_sum]
    simp only [map_smul, circlePolynomial, AddCircle.fourierLp, μ]
  rw [← circlePolynomial_parseval (T := 2 * Real.pi), ← hLp,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousMap.inner_toLp]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal]
  rfl

/-- The sum of squared moduli of the monomials at the evaluation point. -/
def evaluationKernel (n : ℕ) (z : ℂ) : ℝ :=
  ∑ j : Fin (n + 1), ‖z ^ (j : ℕ)‖ ^ 2

theorem polynomial_eval_sq_le {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n) (z : ℂ) :
    ‖P.eval z‖ ^ 2 ≤ boundaryEnergy P * evaluationKernel n z := by
  rw [polynomial_parseval hP, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range]
  calc
    ‖∑ j : Fin (n + 1), P.coeff j * z ^ (j : ℕ)‖ ^ 2 ≤
        (∑ j : Fin (n + 1), ‖P.coeff j‖ * ‖z ^ (j : ℕ)‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using
        norm_sum_le Finset.univ (fun j : Fin (n + 1) => P.coeff j * z ^ (j : ℕ))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- The polynomial with coefficients conjugate to the evaluation monomials. -/
def evaluationExtremizer (n : ℕ) (z : ℂ) : Polynomial ℂ :=
  Polynomial.ofFn (n + 1) (fun j => conj (z ^ (j : ℕ)))

theorem evaluationExtremizer_degree (n : ℕ) (z : ℂ) :
    (evaluationExtremizer n z).natDegree ≤ n :=
  Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) _)

private theorem evaluationExtremizer_coeff {n : ℕ} (z : ℂ) (j : Fin (n + 1)) :
    (evaluationExtremizer n z).coeff j = conj (z ^ (j : ℕ)) :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt

theorem evaluationExtremizer_ne_zero (n : ℕ) (z : ℂ) :
    evaluationExtremizer n z ≠ 0 := by
  intro h
  have h0 := evaluationExtremizer_coeff z (0 : Fin (n + 1))
  simp [h] at h0

theorem evaluationExtremizer_energy (n : ℕ) (z : ℂ) :
    boundaryEnergy (evaluationExtremizer n z) = evaluationKernel n z := by
  rw [polynomial_parseval (evaluationExtremizer_degree n z)]
  simp [coefficientEnergy, evaluationKernel, evaluationExtremizer_coeff]

theorem evaluationExtremizer_eval (n : ℕ) (z : ℂ) :
    (evaluationExtremizer n z).eval z = (evaluationKernel n z : ℂ) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (evaluationExtremizer_degree n z)),
    ← Fin.sum_univ_eq_sum_range]
  simp only [evaluationKernel, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evaluationExtremizer_coeff, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem evaluationExtremizer_attains (n : ℕ) (z : ℂ) :
    ‖(evaluationExtremizer n z).eval z‖ ^ 2 =
      boundaryEnergy (evaluationExtremizer n z) * evaluationKernel n z := by
  rw [evaluationExtremizer_eval, evaluationExtremizer_energy, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]

theorem boundaryEnergy_pos {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n) (hne : P ≠ 0) :
    0 < boundaryEnergy P := by
  rw [polynomial_parseval hP, coefficientEnergy]
  let j : Fin (n + 1) := ⟨P.natDegree, Nat.lt_succ_of_le hP⟩
  have hj : P.coeff j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
    (Finset.single_le_sum (f := fun j : Fin (n + 1) => ‖P.coeff j‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- The optimal squared point-evaluation constant for probability arclength. -/
def pointEvaluationTwo (n : ℕ) (z : ℂ) : ℝ :=
  sSup {k | ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ n ∧
    k = ‖P.eval z‖ ^ 2 / boundaryEnergy P}

theorem pointEvaluationTwo_eq_kernel (n : ℕ) (z : ℂ) :
    pointEvaluationTwo n z = evaluationKernel n z := by
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · let P := evaluationExtremizer n z
    have hP : P.natDegree ≤ n := evaluationExtremizer_degree n z
    have hne : P ≠ 0 := evaluationExtremizer_ne_zero n z
    refine ⟨P, hne, hP, ((div_eq_iff (boundaryEnergy_pos hP hne).ne').mpr ?_).symm⟩
    simpa [mul_comm] using (evaluationExtremizer_attains n z)
  · rintro k ⟨P, hne, hP, rfl⟩
    exact (div_le_iff₀ (boundaryEnergy_pos hP hne)).mpr
      (by simpa [mul_comm] using polynomial_eval_sq_le hP z)

theorem disk_pointEvaluationTwo (n : ℕ) {r : ℝ} (hr : 0 < r) (_hr' : r < 1) :
    (1 - r ^ 2) * pointEvaluationTwo n (r : ℂ) = 1 - r ^ (2 * n + 2) := by
  have hkernel : evaluationKernel n (r : ℂ) = ∑ j ∈ Finset.range (n + 1), (r ^ 2) ^ j := by
    rw [evaluationKernel, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← pow_mul, ← pow_mul,
      Nat.mul_comm (j : ℕ) 2]
  rw [pointEvaluationTwo_eq_kernel, hkernel, mul_neg_geom_sum, ← pow_mul, Nat.mul_add]

theorem circle_pointEvaluationTwo (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    pointEvaluationTwo n z = (n : ℝ) + 1 := by
  rw [pointEvaluationTwo_eq_kernel, evaluationKernel]
  simp [norm_pow, hz]


/-- The probability-arclength mean of the `p`-th power of the boundary modulus. -/
def boundaryMoment (p : ℝ) (P : Polynomial ℂ) : ℝ :=
  ∫ x : AddCircle (2 * Real.pi), ‖P.eval (AddCircle.toCircle x : ℂ)‖ ^ p
    ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩)

theorem boundaryMoment_two (P : Polynomial ℂ) : boundaryMoment 2 P = boundaryEnergy P := by
  simp only [boundaryMoment, boundaryEnergy, Real.rpow_two]

/-- The circle constant, taking the supremum jointly over polynomials and
boundary evaluation points. -/
def circleEvaluation (n : ℕ) (p : ℝ) : ℝ :=
  sSup {k | ∃ (P : Polynomial ℂ) (z : ℂ), P ≠ 0 ∧ P.natDegree ≤ n ∧ ‖z‖ = 1 ∧
    k = ‖P.eval z‖ ^ p / boundaryMoment p P}

theorem circleEvaluation_two (n : ℕ) : circleEvaluation n 2 = (n : ℝ) + 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · let P := evaluationExtremizer n 1
    have hP : P.natDegree ≤ n := evaluationExtremizer_degree n 1
    have hne : P ≠ 0 := evaluationExtremizer_ne_zero n 1
    refine ⟨P, 1, hne, hP, norm_one, ?_⟩
    rw [boundaryMoment_two, Real.rpow_two]
    have hk : evaluationKernel n 1 = (n : ℝ) + 1 := by simp [evaluationKernel]
    rw [← hk, eq_div_iff (boundaryEnergy_pos hP hne).ne']
    simpa [mul_comm] using (evaluationExtremizer_attains n 1).symm
  · rintro k ⟨P, z, hne, hP, hz, rfl⟩
    rw [boundaryMoment_two, Real.rpow_two]
    have hk : evaluationKernel n z = (n : ℝ) + 1 := by simp [evaluationKernel, norm_pow, hz]
    rw [← hk, div_le_iff₀ (boundaryEnergy_pos hP hne)]
    simpa [mul_comm] using polynomial_eval_sq_le hP z

end R552
