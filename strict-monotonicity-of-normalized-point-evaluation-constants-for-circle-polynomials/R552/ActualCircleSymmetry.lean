module
public import R552.ActualCircleVariation
public import Mathlib.Data.Fin.Rev
public import Mathlib.MeasureTheory.Measure.Haar.Unique
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def conjCoeff {n : ℕ} (a : CircleCoeff n) : CircleCoeff n := fun i => conj (a i)
def reverseConjCoeff {n : ℕ} (a : CircleCoeff n) : CircleCoeff n := fun i => conj (a i.rev)

theorem conjCoeff_eval {n : ℕ} (a : CircleCoeff n) (z : ℂ) :
    coeffEval (conjCoeff a) z=conj (coeffEval a (conj z)) := by
  simp [coeffEval,conjCoeff,map_sum,map_mul,map_pow]

theorem conjCoeff_eval_one {n : ℕ} (a : CircleCoeff n) (h : coeffEval a 1=1) :
    coeffEval (conjCoeff a) 1=1 := by rw [conjCoeff_eval,map_one,h,map_one]

theorem conjCoeff_moment {n : ℕ} (p : ℝ) (a : CircleCoeff n) :
    coeffMoment p (conjCoeff a)=coeffMoment p a := by
  have he (x : CirclePoint) : ‖coeffBoundary (conjCoeff a) x‖=‖coeffBoundary a (-x)‖ := by
    unfold coeffBoundary
    rw [conjCoeff_eval,Complex.norm_conj,AddCircle.toCircle_neg]
    rw [Circle.coe_inv_eq_conj]
  unfold coeffMoment
  simp_rw [he]
  letI : Measure.IsAddHaarMeasure circleProbability := inferInstanceAs (Measure.IsAddHaarMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  letI : Measure.IsNegInvariant circleProbability := inferInstanceAs (Measure.IsNegInvariant (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  exact (Measure.measurePreserving_neg circleProbability).integral_comp
    (Homeomorph.neg CirclePoint).measurableEmbedding (fun x => ‖coeffBoundary a x‖^p)

theorem reverseConjCoeff_eval {n : ℕ} (a : CircleCoeff n) {z : ℂ} (hz : ‖z‖=1) :
    coeffEval (reverseConjCoeff a) z=z^n*conj (coeffEval a z) := by
  have hzn : z≠0 := fun h => by simp [h] at hz
  have hunit : z*conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have hstar : conj z=z⁻¹ := by
    rw [←one_div]
    apply (eq_div_iff hzn).2
    simpa [mul_comm] using hunit
  unfold coeffEval reverseConjCoeff
  rw [map_sum,Finset.mul_sum]
  rw [←(Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => conj (a i.rev)*z^(i:ℕ)))]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.revPerm_apply,Fin.rev_rev,map_mul,map_pow,hstar]
  have hi' : (i.rev:ℕ)+(i:ℕ)=n := by simp [Fin.val_rev]; omega
  calc
    _ = conj (a i)*(z^(i.rev:ℕ)) := rfl
    _ = _ := by
      have hp : z^n=z^(i.rev:ℕ)*z^(i:ℕ) := by rw [←pow_add,hi']
      rw [hp,inv_pow]
      field_simp

theorem reverseConjCoeff_eval_one {n : ℕ} (a : CircleCoeff n) (h : coeffEval a 1=1) :
    coeffEval (reverseConjCoeff a) 1=1 := by
  rw [reverseConjCoeff_eval a norm_one,one_pow,h,map_one,mul_one]

theorem reverseConjCoeff_moment {n : ℕ} (p : ℝ) (a : CircleCoeff n) :
    coeffMoment p (reverseConjCoeff a)=coeffMoment p a := by
  unfold coeffMoment coeffBoundary
  apply integral_congr_ae
  filter_upwards with x
  rw [reverseConjCoeff_eval a (Circle.norm_coe _),norm_mul,Complex.norm_conj,norm_pow,Circle.norm_coe,one_pow,one_mul]

theorem actual_extremizer_real_palindromic (n : ℕ) (p : StrictExponent) :
    (∀ i,conj (normalizedExtremizer n p i)=normalizedExtremizer n p i) ∧
    (∀ i,normalizedExtremizer n p i.rev=normalizedExtremizer n p i) := by
  let a := normalizedExtremizer n p
  obtain ⟨ha,hm,hmin⟩ := normalizedExtremizer_spec n p
  have hc : conjCoeff a=a := normalized_point_minimizer_unique p.2
    (conjCoeff_eval_one a ha) ha ((conjCoeff_moment p a).trans hm) hm
  have hr : reverseConjCoeff a=a := normalized_point_minimizer_unique p.2
    (reverseConjCoeff_eval_one a ha) ha ((reverseConjCoeff_moment p a).trans hm) hm
  refine ⟨fun i => congrFun hc i,fun i => ?_⟩
  have h1 := congrFun hr i
  have h2 := congrFun hc i.rev
  change conj (a i.rev)=a i at h1
  change conj (a i.rev)=a i.rev at h2
  exact h2.symm.trans h1

end R552
