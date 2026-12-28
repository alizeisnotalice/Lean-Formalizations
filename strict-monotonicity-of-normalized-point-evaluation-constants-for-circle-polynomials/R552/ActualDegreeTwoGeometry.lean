module
public import R552.ActualRootEntropy
public import R552.ActualCircleGeometry
public import R552.ActualCircleVariation
public import R552.ActualComparisonNumerics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace Interval

def degreeTwoCoeff (l : ℝ) : CircleCoeff 2 :=
  ![(l/2:ℝ), (1-l:ℝ), (l/2:ℝ)]

def degreeTwoValue (l x : ℝ) : ℝ := 1-l+l*x

theorem degreeTwoCoeff_normalized (l : ℝ) :
    coeffEval (degreeTwoCoeff l) 1=1 := by
  simp [coeffEval,degreeTwoCoeff,Fin.sum_univ_succ]
  push_cast
  ring

theorem degreeTwoCoeff_eval (l : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    coeffEval (degreeTwoCoeff l) z=z*(degreeTwoValue l z.re : ℝ) := by
  have hzc : z*conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have hzre : z+conj z=2*(z.re:ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have hh : z^2+1=z*(2*(z.re:ℂ)) := by
    rw [←hzre,mul_add,hzc]; ring
  simp [coeffEval,degreeTwoCoeff,Fin.sum_univ_succ,degreeTwoValue]
  push_cast
  calc
    _ = (l:ℂ)/2*(z^2+1)+z*(1-l) := by ring
    _ = _ := by rw [hh]; ring

theorem degreeTwoCoeff_boundary_norm (l : ℝ) (x : CirclePoint) :
    ‖coeffBoundary (degreeTwoCoeff l) x‖ =
      |degreeTwoValue l (AddCircle.toCircle x:ℂ).re| := by
  unfold coeffBoundary
  rw [degreeTwoCoeff_eval _ _ (Circle.norm_coe _),norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem degreeTwo_extremizer_form (p : StrictExponent) :
    ∃ l : ℝ, normalizedExtremizer 2 p=degreeTwoCoeff l := by
  let a := normalizedExtremizer 2 p
  have hsym := actual_extremizer_real_palindromic 2 p
  have hreal (i:Fin 3) : a i=(a i).re := by
    have h := congrArg Complex.im (hsym.1 i)
    simp only [Complex.conj_im] at h
    apply Complex.ext
    · simp
    · simp; linarith
  have hpal : a 2=a 0 := by simpa [a] using hsym.2 (0:Fin 3)
  have hnorm : a 0+a 1+a 2=1 := by
    simpa [a,coeffEval,Fin.sum_univ_succ,add_assoc] using (normalizedExtremizer_spec 2 p).1
  refine ⟨2*(a 0).re,?_⟩
  funext i
  fin_cases i <;> simp [degreeTwoCoeff]
  · exact hreal 0
  · change a 1 = 1 - (2:ℂ) * ↑(a 0).re
    rw [hpal, hreal 0] at hnorm
    linear_combination hnorm
  · change a 2 = ↑(a 0).re
    rw [hpal]
    exact hreal 0


theorem degreeTwo_extremizer_parameter_pos (p : StrictExponent) {l : ℝ}
    (hl : normalizedExtremizer 2 p=degreeTwoCoeff l) : 1/2<l := by
  let P := coeffPolynomial (normalizedExtremizer 2 p)
  have hn : P.natDegree=2 := actual_extremizer_full_degree p
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree (by intro h; simp [h] at hn),hn]; norm_num)
  have hzunit : ‖z‖=1 := actual_extremizer_unit_roots p z hz
  have hzne : z≠0 := by intro h; simp [h] at hzunit
  have he : coeffEval (degreeTwoCoeff l) z=0 := by
    rw [←hl,←coeffPolynomial_eval]
    exact hz
  rw [degreeTwoCoeff_eval l z hzunit,mul_eq_zero] at he
  have hF : degreeTwoValue l z.re=0 := by exact_mod_cast he.resolve_left hzne
  have hx := abs_le.mp (by simpa [hzunit] using Complex.abs_re_le_norm z)
  have hlpos : 0<l := by
    by_contra! hh
    have hnon := mul_nonneg (neg_nonneg.mpr hh) (sub_nonneg.mpr hx.2)
    unfold degreeTwoValue at hF
    nlinarith
  have hlhalf : 1/2≤l := by
    have hm := mul_nonneg hlpos.le (by linarith [hx.1] : 0≤z.re+1)
    unfold degreeTwoValue at hF
    nlinarith
  refine lt_of_le_of_ne hlhalf ?_
  intro hEq
  have hpform : P=(C (1/4:ℂ)) * (X-C (-1:ℂ))^2 := by
    apply Polynomial.funext
    intro w
    change (coeffPolynomial (normalizedExtremizer 2 p)).eval w=_
    rw [hl,←hEq,coeffPolynomial_eval]
    simp [coeffEval,degreeTwoCoeff,Fin.sum_univ_succ]
    ring
  have hr : P.IsRoot (-1) := by rw [hpform]; simp [Polynomial.IsRoot]
  apply actual_extremizer_unit_simple_roots p (-1) hr
  change (X-C (-1:ℂ))^2 ∣ P
  rw [hpform]
  exact dvd_mul_left _ _

def degreeTwoWeight (l x : ℝ) : ℝ := (Real.sqrt ((1-x)*(x+2*l-1)))⁻¹


end R552
