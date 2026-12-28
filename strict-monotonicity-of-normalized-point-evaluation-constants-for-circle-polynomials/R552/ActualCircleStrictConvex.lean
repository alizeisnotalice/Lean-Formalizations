module
public import R552.ActualCircleRotation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

def midpointCoeff {n : ℕ} (a b : CircleCoeff n) : CircleCoeff n := fun i => (a i+b i)/2

theorem coeffEval_midpoint {n : ℕ} (a b : CircleCoeff n) (z : ℂ) :
    coeffEval (midpointCoeff a b) z=(coeffEval a z+coeffEval b z)/2 := by
  unfold coeffEval midpointCoeff
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi; ring

theorem norm_power_midpoint_le {p : ℝ} (hp : 1<p) (x y : ℂ) :
    ‖(x+y)/2‖^p≤(‖x‖^p+‖y‖^p)/2 := by
  have h := (convexOn_rpow hp.le).2 (norm_nonneg x) (norm_nonneg y)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  have hh : ((‖x‖+‖y‖)/2)^p≤(‖x‖^p+‖y‖^p)/2 := by
    simpa only [smul_eq_mul,div_eq_mul_inv,add_mul,mul_comm (2:ℝ)⁻¹,one_mul] using h
  apply le_trans _ hh
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by linarith)
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

theorem norm_power_midpoint_lt {p : ℝ} (hp : 1<p) {x y : ℂ} (hxy : x≠y) :
    ‖(x+y)/2‖^p<(‖x‖^p+‖y‖^p)/2 := by
  by_cases hn : ‖x‖=‖y‖
  · have hpar := parallelogram_law_with_norm ℂ x y
    have hsub : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hnorm : ‖x+y‖<2*‖x‖ := by
      by_contra! h
      nlinarith [sq_nonneg ‖x+y‖,norm_nonneg x]
    have hhalf : ‖(x+y)/2‖<‖x‖ := by
      rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
      linarith
    rw [←hn]
    simpa using Real.rpow_lt_rpow (norm_nonneg _) hhalf (by linarith : 0<p)
  · have h := (strictConvexOn_rpow hp).2 (norm_nonneg x) (norm_nonneg y) hn
      (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
    have hstrict : ((‖x‖+‖y‖)/2)^p<(‖x‖^p+‖y‖^p)/2 := by
      simpa only [smul_eq_mul,div_eq_mul_inv,add_mul,mul_comm (2:ℝ)⁻¹,one_mul] using h
    apply lt_of_le_of_lt _ hstrict
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by linarith)
    rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

theorem coeffBoundary_distinct {n : ℕ} {a b : CircleCoeff n} (h : a≠b) :
    ∃ x : CirclePoint,coeffBoundary a x≠coeffBoundary b x := by
  by_contra! hh
  have he (x : CirclePoint) : coeffBoundary (a-b) x=0 := by
    unfold coeffBoundary coeffEval
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hh x)
  have hM := coeffMoment_pos (n:=n) (p:=2) (by norm_num) (sub_ne_zero.mpr h)
  simp [coeffMoment,he] at hM

theorem coeffMoment_midpoint_lt {n : ℕ} {p : ℝ} (hp : 1<p) {a b : CircleCoeff n}
    (hab : a≠b) : coeffMoment p (midpointCoeff a b)<(coeffMoment p a+coeffMoment p b)/2 := by
  let f (x : CirclePoint) := (‖coeffBoundary a x‖^p+‖coeffBoundary b x‖^p)/2-
    ‖coeffBoundary (midpointCoeff a b) x‖^p
  have hcont (a : CircleCoeff n) : Continuous (fun x : CirclePoint => ‖coeffBoundary a x‖^p) :=
    ((coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)).norm).rpow_const
      (fun _ => Or.inr (by linarith))
  have hf : Continuous f := (((hcont a).add (hcont b)).div_const 2).sub (hcont _)
  have he (x : CirclePoint) : coeffBoundary (midpointCoeff a b) x=
      (coeffBoundary a x+coeffBoundary b x)/2 := coeffEval_midpoint a b _
  have hnn : ∀ x,0≤f x := by
    intro x; dsimp [f]; rw [he]
    exact sub_nonneg.mpr (norm_power_midpoint_le hp _ _)
  obtain ⟨x,hx⟩ := coeffBoundary_distinct hab
  have hxp : 0<f x := by dsimp [f]; rw [he]; exact sub_pos.mpr (norm_power_midpoint_lt hp hx)
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ:=circleProbability) (HasCompactSupport.of_compactSpace _) hnn hxp.ne'
  have hint (a : CircleCoeff n) := (hcont a).integrable_of_hasCompactSupport
    (μ:=circleProbability) (HasCompactSupport.of_compactSpace _)
  unfold f at hi
  have hi1 : Integrable (fun t : CirclePoint => (‖coeffBoundary a t‖^p+‖coeffBoundary b t‖^p)/2) circleProbability :=
    ((hint a).add (hint b)).div_const 2
  rw [integral_sub hi1 (hint (midpointCoeff a b)),integral_div,integral_add (hint a) (hint b)] at hi
  exact sub_pos.mp hi

theorem normalized_point_minimizer_unique {n : ℕ} {p : ℝ} (hp : 1<p) {z : ℂ}
    {a b : CircleCoeff n} (ha : coeffEval a z=1) (hb : coeffEval b z=1)
    (hMa : coeffMoment p a=pointMinimum n p z)
    (hMb : coeffMoment p b=pointMinimum n p z) : a=b := by
  by_contra h
  have hc : coeffEval (midpointCoeff a b) z=1 := by rw [coeffEval_midpoint,ha,hb]; norm_num
  obtain ⟨c,hc',hm,hmin⟩ := pointMinimum_attained (n:=n) (by linarith : 0<p) z
  have hle := hmin _ hc
  have hlt := coeffMoment_midpoint_lt hp h
  rw [hm] at hle
  linarith

end R552
