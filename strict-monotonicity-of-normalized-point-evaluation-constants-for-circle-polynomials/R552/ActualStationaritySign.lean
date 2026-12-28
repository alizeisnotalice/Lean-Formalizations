module
public import R552.ActualCircleSymmetry
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

theorem actual_stationarity_sign {n : ℕ} {p : ℝ} (hp : 1<p)
    (a b : CircleCoeff n) (ha : coeffEval a 1=1) (hb : coeffEval b 1=0)
    (hm : coeffMoment p a=pointMinimum n p 1)
    (hpos : ∀ t,0≤ inner ℝ (coeffBoundary a t) (coeffBoundary b t))
    (hstrict : ∃ t,0< inner ℝ (coeffBoundary a t) (coeffBoundary b t)) : False := by
  let g (t : CirclePoint) := powerVariation p (coeffBoundary a t) (coeffBoundary b t)
  have hcont (c : CircleCoeff n) : Continuous (coeffBoundary c) :=
    coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous g := (powerVariation_continuous hp).comp ((hcont a).prodMk (hcont b))
  have hnonneg (t : CirclePoint) : 0≤g t :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)) (hpos t)
  obtain ⟨t,ht⟩ := hstrict
  have hA : coeffBoundary a t≠0 := fun h => by simp [h] at ht
  have hgt : 0<g t :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hA) _)) ht
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := hg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ:=circleProbability) (HasCompactSupport.of_compactSpace _) hnonneg hgt.ne'
  have hz := actual_point_stationarity hp a b ha hb hm
  change (∫ t,g t ∂circleProbability)=0 at hz
  linarith

theorem actual_circle_avoid_finitely_many (E : Set ℂ) (hE : E.Finite) :
    ∃ t : CirclePoint,(AddCircle.toCircle t : ℂ)∉E := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  have hinj : Function.Injective (fun t : CirclePoint => (AddCircle.toCircle t:ℂ)) :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle (by positivity : 2*Real.pi≠0))
  by_contra! h
  have hf : ((fun t : CirclePoint => (AddCircle.toCircle t:ℂ)) ⁻¹' E).Finite :=
    Set.Finite.preimage hinj.injOn hE
  have he : (fun t : CirclePoint => (AddCircle.toCircle t:ℂ)) ⁻¹' E=univ := by
    ext t; simp [h t]
  rw [he] at hf
  exact (Set.infinite_univ hf)

theorem actual_circle_polynomial_avoid {Q : Polynomial ℂ} (hQ : Q≠0) (w : ℂ) :
    ∃ t : CirclePoint,Q.eval (AddCircle.toCircle t:ℂ)≠0 ∧
      (AddCircle.toCircle t:ℂ)≠1 ∧ (AddCircle.toCircle t:ℂ)≠w := by
  let E : Set ℂ := insert 1 (insert w {z | Q.IsRoot z})
  have hE : E.Finite := (Polynomial.finite_setOfPred_isRoot hQ).insert _ |>.insert _
  obtain ⟨t,ht⟩ := actual_circle_avoid_finitely_many E hE
  refine ⟨t,?_,?_,?_⟩
  · intro h; exact ht (by simp [E,Polynomial.IsRoot,h])
  · intro h; exact ht (by simp [E,h])
  · intro h; exact ht (by simp [E,h])

theorem actual_polynomial_stationarity_sign {n : ℕ} {p : ℝ} (hp : 1<p)
    (a : CircleCoeff n) (B : Polynomial ℂ) (hB : B.natDegree≤n)
    (ha : coeffEval a 1=1) (hb : B.eval 1=0)
    (hm : coeffMoment p a=pointMinimum n p 1)
    (hpos : ∀ z:ℂ,‖z‖=1→0≤ inner ℝ ((coeffPolynomial a).eval z) (B.eval z))
    (hstrict : ∃ t : CirclePoint,0< inner ℝ ((coeffPolynomial a).eval (AddCircle.toCircle t:ℂ))
      (B.eval (AddCircle.toCircle t:ℂ))) : False := by
  let b : CircleCoeff n := fun i => B.coeff i
  have he : coeffPolynomial b=B := coeffPolynomial_recover B hB
  have hb' : coeffEval b 1=0 := by rw [←coeffPolynomial_eval,he,hb]
  apply actual_stationarity_sign hp a b ha hb' hm
  · intro t
    unfold coeffBoundary
    rw [←coeffPolynomial_eval,←coeffPolynomial_eval,he]
    exact hpos _ (Circle.norm_coe _)
  · obtain ⟨t,ht⟩ := hstrict
    refine ⟨t,?_⟩
    unfold coeffBoundary
    rw [←coeffPolynomial_eval,←coeffPolynomial_eval,he]
    exact ht

end R552
