module
public import R552.ActualDegreeTwoStationarity
public import R552.ActualDegreeTwoIBP
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators Interval

theorem degreeTwo_arc_cos {l : ℝ} (hl : 0<l) (f : ℝ→ℝ) :
    (∫ t in (0:ℝ)..Real.pi, f (degreeTwoValue l (Real.cos t))) =
       ∫ x in 1-2*l..1, f x*degreeTwoWeight l x := by
  rw [←Chebyshev.integral_measureT_eq_integral_cos (f:=fun x=>f (degreeTwoValue l x)),Chebyshev.integral_measureT]
  simp_rw [Real.sqrt_inv]
  have H := intervalIntegral.integral_comp_mul_add (a:=(-1:ℝ)) (b:=1) (c:=l) (fun x=>f x*degreeTwoWeight l x) hl.ne' (1-l)
  simp only [smul_eq_mul] at H
  rw [show l*(-1)+(1-l)=1-2*l by ring, show l*1+(1-l)=1 by ring] at H
  have H' : (∫ x in -1..1, f (degreeTwoValue l x)*degreeTwoWeight l (degreeTwoValue l x)) =
       l⁻¹*∫ x in 1-2*l..1,f x*degreeTwoWeight l x := by
    convert H using 2 <;> simp [degreeTwoValue] <;> ring
  rw [show (fun x => f (degreeTwoValue l x)*degreeTwoWeight l (degreeTwoValue l x))=
      (fun x => l⁻¹*(f (degreeTwoValue l x)*(Real.sqrt (1-x^2))⁻¹)) by
      funext x; rw [degreeTwoWeight_affine l hl]; ring,
      intervalIntegral.integral_const_mul] at H'
  exact mul_left_cancel₀ (inv_ne_zero hl.ne') H'

theorem degreeTwo_J_at_two :
    (∫ x in -(1/3:ℝ)..1, degreeTwoJ 2 x*degreeTwoWeight (2/3) x)=0 := by
  rw [show -(1/3:ℝ)=1-2*(2/3) by norm_num,←degreeTwo_arc_cos (by norm_num : (0:ℝ)<2/3)]
  have he (t:ℝ) : degreeTwoJ 2 (degreeTwoValue (2/3) (Real.cos t)) =
      (2/9:ℝ)+(2/9)*Real.cos t-(4/9)*Real.cos t^2 := by
    unfold degreeTwoJ degreeTwoSigned degreeTwoValue
    norm_num; ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]
  · simp [Real.sin_pi,Real.sin_zero]; ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem degreeTwoSigned_strictMono {p : ℝ} (hp : 2<p) : StrictMono (degreeTwoSigned p) := by
  intro x y hxy
  have he (u:ℝ) (hu:0≤u) : degreeTwoSigned p u=u^(p-1) := by
    unfold degreeTwoSigned; rw [abs_of_nonneg hu]
    rcases eq_or_lt_of_le hu with h|h
    · subst u; simp [Real.zero_rpow (by linarith : p-1≠0)]
    rw [mul_comm,←Real.rpow_add_one h.ne']; congr 1; ring
  have hn (u:ℝ) (hu:u<0) : degreeTwoSigned p u=-(-u)^(p-1) := by
    unfold degreeTwoSigned; rw [abs_of_neg hu]
    calc
      _ = -((-u)^(p-2)*(-u)) := by ring
      _ = _ := by rw [←Real.rpow_add_one (neg_pos.mpr hu).ne',show p-2+1=p-1 by ring]
  by_cases hx : 0≤x
  · rw [he _ hx,he _ (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy (by linarith)
  · have hx' := lt_of_not_ge hx
    rw [hn _ hx']
    by_cases hy : 0≤y
    · rw [he _ hy]
      exact lt_of_lt_of_le (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx') _)) (Real.rpow_nonneg hy _)
    · have hy' := lt_of_not_ge hy
      rw [hn _ hy',neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_nonneg.mpr hy'.le) (by linarith) (by linarith)

theorem degreeTwo_reflect_density (x : ℝ) (hx : x∈Ioo (0:ℝ) (1/3)) :
    (1-x)*degreeTwoWeight (2/3) x ≤ (1+x)*degreeTwoWeight (2/3) (-x) := by
  have h1 : 0<1-x := by linarith [hx.2]
  have h2 : 0<x+1/3 := by linarith [hx.1]
  have h3 : 0<1+x := by linarith [hx.1]
  have h4 : 0<(-x)+1/3 := by linarith [hx.2]
  have hr (y:ℝ) (hy1:0<1-y) (hy2:0<y+1/3) :
     (1-y)*degreeTwoWeight (2/3) y=Real.sqrt (1-y)/Real.sqrt (y+1/3) := by
    unfold degreeTwoWeight
    rw [show y+2*(2/3)-1=y+1/3 by ring,Real.sqrt_mul hy1.le]
    field_simp [Real.sqrt_ne_zero'.mpr hy1,Real.sqrt_ne_zero'.mpr hy2]
    rw [Real.sq_sqrt hy1.le]
  rw [hr x h1 h2,show 1+x=1-(-x) by ring,hr (-x) (by linarith) h4]
  apply div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith [hx.1])) (Real.sqrt_pos.2 h4)
  exact Real.sqrt_le_sqrt (by linarith [hx.1])

end R552
