module
public import R552.Theorem
public import R552.CircleCounterexample
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

abbrev CirclePoint := AddCircle (2*Real.pi)
instance circlePeriod_positive : Fact (0<2*Real.pi) := ⟨by positivity⟩
def circleProbability : Measure CirclePoint := @AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩
instance circleProbability_isProbabilityMeasure : IsProbabilityMeasure circleProbability := inferInstanceAs (IsProbabilityMeasure (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
abbrev CircleCoeff (n : ℕ) := Fin (n+1)→ℂ
def coeffPolynomial {n : ℕ} (a : CircleCoeff n) : Polynomial ℂ := Polynomial.ofFn (n+1) a

def coeffEval {n : ℕ} (a : CircleCoeff n) (z : ℂ) : ℂ := ∑ i : Fin (n+1),a i*z^(i:ℕ)

theorem coeffPolynomial_degree {n : ℕ} (a : CircleCoeff n) : (coeffPolynomial a).natDegree≤n :=
  Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) _)

theorem coeffPolynomial_coeff {n : ℕ} (a : CircleCoeff n) (i : Fin (n+1)) :
    (coeffPolynomial a).coeff i=a i := Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt

theorem coeffPolynomial_eq_zero {n : ℕ} (a : CircleCoeff n) : coeffPolynomial a=0 ↔ a=0 := by
  constructor
  · intro h
    funext i
    simpa [h] using (coeffPolynomial_coeff a i).symm
  · rintro rfl
    simp [coeffPolynomial]

theorem coeffPolynomial_recover {n : ℕ} (P : Polynomial ℂ) (hP : P.natDegree≤n) :
    coeffPolynomial (fun i : Fin (n+1)=>P.coeff i)=P := by
  ext i
  by_cases h:i<n+1
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ h
  · rw [coeffPolynomial,Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem coeffPolynomial_eval {n : ℕ} (a : CircleCoeff n) (z : ℂ) :
    (coeffPolynomial a).eval z=coeffEval a z := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (coeffPolynomial_degree a)),←Fin.sum_univ_eq_sum_range]
  simp [coeffEval,coeffPolynomial_coeff]

theorem coeffEval_continuous (n : ℕ) : Continuous (fun q : CircleCoeff n × ℂ =>coeffEval q.1 q.2) := by
  unfold coeffEval
  exact continuous_finsetSum _ (fun i _=>((continuous_apply i).comp continuous_fst).mul (continuous_snd.pow _))

theorem coeffEval_smul {n : ℕ} (a : CircleCoeff n) (c z : ℂ) :
    coeffEval (c • a) z=c*coeffEval a z := by
  unfold coeffEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

def coeffBoundary {n : ℕ} (a : CircleCoeff n) (x : CirclePoint) : ℂ :=
  coeffEval a (AddCircle.toCircle x : ℂ)

theorem coeffBoundary_continuous {n : ℕ} :
    Continuous (fun q : CircleCoeff n × CirclePoint =>coeffBoundary q.1 q.2) := by
  exact (coeffEval_continuous n).comp
    (continuous_fst.prodMk ((continuous_induced_dom.comp AddCircle.continuous_toCircle).comp continuous_snd))

def coeffMoment {n : ℕ} (p : ℝ) (a : CircleCoeff n) : ℝ :=
  ∫ x, ‖coeffBoundary a x‖^p ∂circleProbability

theorem coeffMoment_eq_boundaryMoment {n : ℕ} (p : ℝ) (a : CircleCoeff n) :
    coeffMoment p a=boundaryMoment p (coeffPolynomial a) := by
  unfold coeffMoment boundaryMoment coeffBoundary
  simp_rw [coeffPolynomial_eval]
  rfl

theorem coeffMoment_nonneg {n : ℕ} (p : ℝ) (a : CircleCoeff n) : 0≤coeffMoment p a :=
  integral_nonneg fun x=>Real.rpow_nonneg (norm_nonneg _) _

theorem coeffMoment_smul {n : ℕ} (p : ℝ) (a : CircleCoeff n) (c : ℂ) :
    coeffMoment p (c • a)=‖c‖^p*coeffMoment p a := by
  unfold coeffMoment coeffBoundary
  simp_rw [coeffEval_smul,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [integral_const_mul]

theorem coeffMoment_pos {n : ℕ} {p : ℝ} (hp : 0<p) {a : CircleCoeff n} (ha : a≠0) :
    0<coeffMoment p a := by
  have hf : Continuous (fun x : CirclePoint=>‖coeffBoundary a x‖^p) :=
    ((coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)).norm).rpow_const
      (fun _=>Or.inr hp.le)
  have hfi : Integrable (fun x : CirclePoint=>‖coeffBoundary a x‖^p) circleProbability :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply lt_of_le_of_ne (coeffMoment_nonneg p a)
  intro h
  have he := (integral_eq_zero_iff_of_nonneg (fun x=>Real.rpow_nonneg (norm_nonneg _) _) hfi).mp h.symm
  have he2 : ∀ᵐ x ∂circleProbability,‖coeffBoundary a x‖^2=0 := by
    filter_upwards [he] with x hx
    change ‖coeffBoundary a x‖^p=0 at hx
    rw [(Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp hx |>.1]
    norm_num
  have hz : coeffMoment 2 a=0 := by
    simp only [coeffMoment,Real.rpow_two]
    exact integral_eq_zero_of_ae he2
  rw [coeffMoment_eq_boundaryMoment,boundaryMoment_two,polynomial_parseval (coeffPolynomial_degree a)] at hz
  apply ha
  funext i
  have h0 : ‖(coeffPolynomial a).coeff i‖^2≤coefficientEnergy (fun j : Fin (n+1)=>(coeffPolynomial a).coeff j) :=
    Finset.single_le_sum (f:=fun j : Fin (n+1) => ‖(coeffPolynomial a).coeff j‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  rw [hz,coeffPolynomial_coeff] at h0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])

theorem coeffMoment_joint_continuous {n : ℕ} :
    Continuous (fun q : {p : ℝ // 0<p} × CircleCoeff n => coeffMoment q.1 q.2) := by
  letI : LocallyCompactSpace {p : ℝ // 0<p} := (isOpen_Ioi (a:=(0:ℝ))).locallyCompactSpace
  let f (q : {p : ℝ // 0<p} × CircleCoeff n) (x : CirclePoint) := ‖coeffBoundary q.2 x‖^(q.1:ℝ)
  have h : Continuous (Function.uncurry f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let g (q : ({p : ℝ // 0<p} × CircleCoeff n) × CirclePoint) := (‖coeffBoundary q.1.2 q.2‖,(q.1.1:ℝ))
    have hg : Continuous g := (coeffBoundary_continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).norm.prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    exact (Real.continuousAt_rpow_of_pos (g x) x.1.1.property).comp hg.continuousAt
  simpa [f,coeffMoment,Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=circleProbability) h (s:=univ) isCompact_univ)

/-- The actual optimal evaluation ratio at an arbitrary complex point. -/
def pointEvaluation (n : ℕ) (p : ℝ) (z : ℂ) : ℝ :=
  sSup {v | ∃ P : Polynomial ℂ,P≠0 ∧ P.natDegree≤n ∧ v=‖P.eval z‖^p/boundaryMoment p P}

theorem pointEvaluation_two (n : ℕ) (z : ℂ) : pointEvaluation n 2 z=pointEvaluationTwo n z := by
  simp [pointEvaluation,pointEvaluationTwo,boundaryMoment_two,Real.rpow_two]

theorem literal_disk_pTwo (n : ℕ) {r : ℝ} (hr : 0<r) (hr' : r<1) :
    (1-r^2)*pointEvaluation n 2 (r:ℂ)=1-r^((n:ℝ)*2+2) := by
  rw [pointEvaluation_two,disk_pointEvaluationTwo n hr hr']
  congr 1
  rw [←Real.rpow_natCast]
  push_cast
  ring_nf

end R552
