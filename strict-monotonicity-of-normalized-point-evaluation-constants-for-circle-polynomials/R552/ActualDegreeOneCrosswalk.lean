module
public import R552.ActualArgmaxContinuity
public import R552.ActualCircleGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal Interval BigOperators

theorem coeffBoundary_degreeOne (a : CircleCoeff 1) (t : ℝ) :
    coeffBoundary a ((2*t:ℝ):CirclePoint)=linearCirclePolynomial (a 0) (a 1) t := by
  rw [coeffBoundary,coeffEval,Fin.sum_univ_two,circle_toCircle_real]
  simp [linearCirclePolynomial]

theorem coeffMoment_degreeOne {p : ℝ} (a : CircleCoeff 1) :
    coeffMoment p a=linearCircleMean p (a 0) (a 1) := by
  let f (x : CirclePoint) := ‖coeffBoundary a x‖^p
  change (∫ x,f x ∂circleProbability)=_
  rw [circleProbability,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) (-Real.pi)]
  have he : -Real.pi+2*Real.pi=Real.pi := by ring
  rw [he]
  have hsub := intervalIntegral.integral_comp_mul_right
    (a:=-(Real.pi/2)) (b:=Real.pi/2) (c:=2) (fun x => f (x:CirclePoint)) (by norm_num : (2:ℝ)≠0)
  simp only [smul_eq_mul] at hsub ⊢
  have hsub' : (∫ t in -(Real.pi/2)..Real.pi/2, f ((2*t:ℝ):CirclePoint))=(1/2:ℝ)*∫ t in -Real.pi..Real.pi,f (t:CirclePoint) := by
    convert hsub using 2 <;> ring
  unfold f at hsub'
  simp_rw [coeffBoundary_degreeOne] at hsub'
  unfold linearCircleMean
  rw [hsub']
  field_simp
  ring

theorem circleMinimum_degreeOne {p : ℝ} (hp : 0<p) :
    circleMinimum 1 p=cosineCircleMean p := by
  obtain ⟨a,ha,hm,hmin⟩ := circleMinimum_attained (n:=1) hp
  have ha' : a 0+a 1=1 := by simpa [coeffEval,Fin.sum_univ_two] using ha
  have hlow := linearCircleMean_lower hp ha'
  rw [←coeffMoment_degreeOne,hm] at hlow
  let b : CircleCoeff 1 := fun _ => 1/2
  have hb : coeffEval b 1=1 := by norm_num [coeffEval,Fin.sum_univ_two,b]
  have hhigh := hmin b hb
  rw [hm,coeffMoment_degreeOne] at hhigh
  change circleMinimum 1 p≤linearCircleMean p (1/2) (1/2) at hhigh
  rw [linearCircleMean_half] at hhigh
  exact le_antisymm hhigh hlow

theorem circleEvaluation_degreeOne {p : ℝ} (hp : 0<p) :
    circleEvaluation 1 p=linearCircleConstant p := by
  rw [linearCircleConstant_eq_inv_mean hp,←circleMinimum_degreeOne hp,circleMinimum,inv_inv]

theorem literal_degree_one_counterexample :
    ∃ p : ℝ,0<p ∧ p<1 ∧ normalizedCircleEvaluation 1 p<normalizedCircleEvaluation 1 1 := by
  obtain ⟨p,hp,hp1,h⟩ := linearCircleConstant_counterexample
  refine ⟨p,hp,hp1,?_⟩
  simpa [normalizedCircleEvaluation,normalizedLinearCircleConstant,circleEvaluation_degreeOne hp,
    circleEvaluation_degreeOne (p:=1) (by norm_num)] using h

end R552
