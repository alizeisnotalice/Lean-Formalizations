module
public import R552.ActualCircleExtremal
public import Mathlib.MeasureTheory.Group.Integral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

def rotateCoeff {n : ℕ} (ζ : ℂ) (a : CircleCoeff n) : CircleCoeff n :=
  fun i => a i*ζ^(i:ℕ)

theorem rotateCoeff_eval {n : ℕ} (ζ z : ℂ) (a : CircleCoeff n) :
    coeffEval (rotateCoeff ζ a) z=coeffEval a (ζ*z) := by
  unfold coeffEval rotateCoeff
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow]; ring

theorem rotateCoeff_nonzero {n : ℕ} {ζ : ℂ} (hζ : ζ≠0) (a : CircleCoeff n) (ha : a≠0) :
    rotateCoeff ζ a≠0 := by
  intro h
  apply ha
  funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_right (pow_ne_zero _ hζ)

theorem rotateCoeff_moment {n : ℕ} (p : ℝ) {ζ : ℂ} (hζ : ‖ζ‖=1) (a : CircleCoeff n) :
    coeffMoment p (rotateCoeff ζ a)=coeffMoment p a := by
  let ζ' : Circle := ⟨ζ,by change ζ ∈ Metric.sphere (0:ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hζ⟩
  let e := AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)
  let y := e.symm ζ'
  have hy : (AddCircle.toCircle y : ℂ)=ζ := by
    rw [←AddCircle.homeomorphCircle_apply (by positivity : (2*Real.pi)≠0)]
    exact congrArg Subtype.val (e.apply_symm_apply ζ')
  have he (x : CirclePoint) : coeffBoundary (rotateCoeff ζ a) x=coeffBoundary a (x+y) := by
    unfold coeffBoundary
    rw [rotateCoeff_eval,AddCircle.toCircle_add,Circle.coe_mul,hy,mul_comm]
  unfold coeffMoment
  simp_rw [he]
  letI : circleProbability.IsAddRightInvariant := inferInstanceAs (Measure.IsAddRightInvariant
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  exact (measurePreserving_add_right circleProbability y).integral_comp
    (Homeomorph.addRight y).measurableEmbedding (fun x => ‖coeffBoundary a x‖^p)

theorem circleEvaluation_eq_pointOne {n : ℕ} {p : ℝ} (hp : 0<p) :
    circleEvaluation n p=pointEvaluation n p 1 := by
  have he : {k | ∃ (P : Polynomial ℂ) (z : ℂ), P≠0 ∧ P.natDegree≤n ∧ ‖z‖=1 ∧
      k=‖P.eval z‖^p/boundaryMoment p P} =
      {k | ∃ P : Polynomial ℂ,P≠0 ∧ P.natDegree≤n ∧ k=‖P.eval 1‖^p/boundaryMoment p P} := by
    ext v
    constructor
    · rintro ⟨P,z,hne,hdeg,hz,rfl⟩
      let a : CircleCoeff n := fun i => P.coeff i
      have hP : coeffPolynomial a=P := coeffPolynomial_recover P hdeg
      have ha : a≠0 := fun hh => hne (by rw [←hP,hh]; simp [coeffPolynomial])
      let b := rotateCoeff z a
      have hbn : b≠0 := rotateCoeff_nonzero (fun h => by simp [h] at hz) a ha
      refine ⟨coeffPolynomial b,(coeffPolynomial_eq_zero b).not.mpr hbn,coeffPolynomial_degree b,?_⟩
      rw [←coeffMoment_eq_boundaryMoment,←hP,←coeffMoment_eq_boundaryMoment,coeffPolynomial_eval,
        coeffPolynomial_eval,rotateCoeff_eval,mul_one,rotateCoeff_moment p hz]
    · rintro ⟨P,hP,hdeg,rfl⟩
      exact ⟨P,1,hP,hdeg,norm_one,rfl⟩
  unfold circleEvaluation pointEvaluation
  rw [he]

theorem circleEvaluation_continuousOn (n : ℕ) : ContinuousOn (circleEvaluation n) (Ioi 0) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have h : Continuous (fun p : PositiveExponent => pointEvaluation n p 1) :=
    (pointEvaluation_continuous n).comp (continuous_id.prodMk continuous_const)
  change Continuous (fun p : PositiveExponent => circleEvaluation n p)
  rw [show (fun p : PositiveExponent => circleEvaluation n p) = (fun p : PositiveExponent => pointEvaluation n p 1) from funext (fun p => circleEvaluation_eq_pointOne p.property)]
  exact h

theorem circleEvaluation_positive {n : ℕ} {p : ℝ} (hp : 0<p) : 0<circleEvaluation n p := by
  rw [circleEvaluation_eq_pointOne hp]
  exact pointEvaluation_pos hp 1

def circleMinimum (n : ℕ) (p : ℝ) := (circleEvaluation n p)⁻¹

theorem circleMinimum_attained {n : ℕ} {p : ℝ} (hp : 0<p) :
    ∃ a : CircleCoeff n, coeffEval a 1=1 ∧ coeffMoment p a=circleMinimum n p ∧
      ∀ b : CircleCoeff n,coeffEval b 1=1→coeffMoment p a≤coeffMoment p b := by
  unfold circleMinimum
  rw [circleEvaluation_eq_pointOne hp]
  exact pointMinimum_attained hp 1

end R552
