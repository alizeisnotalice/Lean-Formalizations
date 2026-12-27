module

public import EuclideanBallJN.WeakIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal
noncomputable section
namespace EuclideanBallJN.PaperV2
variable {d : ℕ} {s t : ℝ} {z : Point d}

/-- Density carried by the unit-volume budget, with the sharp power of s. -/
theorem peak_mass (hd : 0 < (d:ℝ)) (hs : 0<s) :
    peak d (2*s^2/(d:ℝ)) * (unitBall d).mass ≤ exp ((d:ℝ)*(1/2-log s)) := by
  let t := 2*s^2/(d:ℝ)
  let B : Ball d := ⟨0,s,hs⟩
  have ht : 0<t := by unfold t; positivity
  have hdt : (d:ℝ)*t=2*B.radius^2 := mul_div_cancel₀ _ hd.ne'
  have hsmall : edge d t * B.mass ≤ 1 := by
    have h := setIntegral_mono_on (f:=fun _ : Point d => edge d t) (g:=kernel t B.center)
      (integrable_const _ : Integrable _ (volume.restrict B.region)) (kernel_integrable ht B.center).integrableOn
      B.meas (fun y hy => kernel_edge ht hdt hy)
    rw [setIntegral_const,smul_eq_mul,mul_comm] at h
    exact h.trans (heat_le_one ht B.center B.region)
  rw [B.mass_eq] at hsmall
  change peak d t * exp (-(d:ℝ)/2)*(s^d*(unitBall d).mass) ≤ 1 at hsmall
  have hp : s^d=exp ((d:ℝ)*log s) := by rw [exp_nat_mul,exp_log hs]
  rw [hp] at hsmall
  have hx : peak d t * (unitBall d).mass * exp (-((d:ℝ)*(1/2-log s))) ≤ 1 := by
    rwa [show -((d:ℝ)*(1/2-log s)) = -(d:ℝ)/2 + (d:ℝ)*log s by ring, exp_add,
      show peak d t*(unitBall d).mass*(exp (-(d:ℝ)/2)*exp ((d:ℝ)*log s)) =
        peak d t*exp (-(d:ℝ)/2)*(exp ((d:ℝ)*log s)*(unitBall d).mass) by ring]
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at hx
  exact hx

private theorem quarter_outside (ht : 0<t) (z : Point d) {r : ℝ} (hr : 0<r) :
    heat t z (ball z r)ᶜ ≤ exp ((d:ℝ)*log 2-3*r^2/(4*t)) := by
  let C := exp ((d:ℝ)*log 2-3*r^2/(4*t))
  have ht' : 0<4*t := by positivity
  have hK (y : Point d) (hy : y∈(ball z r)ᶜ) : kernel t z y ≤ C*kernel (4*t) z y := by
    have hdist : r≤‖y-z‖ := by simpa [mem_ball,dist_eq_norm] using hy
    rw [kernel_ratio ht (show t≤4*t by linarith) z y z]
    apply mul_le_mul_of_nonneg_right _ (kernel_pos ht' _ _).le
    apply exp_le_exp.mpr
    rw [mul_div_cancel_right₀ _ ht.ne',show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    have h := pow_le_pow_left₀ hr.le hdist 2
    field_simp
    nlinarith only [h]
  have h0 : 0<C := exp_pos _
  refine (setIntegral_mono_on (kernel_integrable ht _).integrableOn
    ((kernel_integrable ht' _).const_mul C).integrableOn measurableSet_ball.compl hK).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right h0.le (heat_le_one ht' _ _)

private theorem log_small (hs : 0<s) (hs' : s≤1/64) :
    1/2-log s+log 2 ≤ 6*(1/(64*s))^2 := by
  let x := 1/(64*s)
  have hx : 1≤x := (one_le_div (by positivity)).mpr (by linarith)
  have hxl : log x ≤ x-1 := log_le_sub_one_of_pos (by linarith)
  have hxs : log x = -6*log 2-log s := by
    dsimp [x]
    rw [one_div,log_inv,log_mul (by norm_num) hs.ne',
      show (64:ℝ)=2^6 by norm_num,log_pow]
    ring
  change _ ≤ 6*x^2
  nlinarith only [hxl,hxs,log_two_lt_d9,sq_nonneg (x-1),hx]

/-- Both the exterior weighted f cost and the exterior near-median cost have
dimension-free bounds for all s≤1/64, including arbitrarily small scales. -/
theorem outside_cost (hd : 0<(d:ℝ)) (hs : 0<s) (hs' : s≤1/64) (z : Point d) :
    let t := 2*s^2/(d:ℝ)
    let V := (unitBall d).mass
    peak d t * V * heat t z (ball z (1/16))ᶜ ≤ 1 ∧
    ∀ y : Point d, y∉ball z (1/16) → kernel t z y * V ≤ 1 := by
  dsimp only
  let t := 2*s^2/(d:ℝ)
  let V := (unitBall d).mass
  have ht : 0<t := by dsimp [t]; positivity
  have hV : 0≤V := (unitBall d).mass_pos.le
  have hA := peak_mass hd hs
  change peak d t*V ≤ _ at hA
  have hex : (1/16:ℝ)^2/t = (d:ℝ)*(8*(1/(64*s))^2) := by dsimp [t]; field_simp; ring
  have hlog := log_small hs hs'
  constructor
  · have hB := quarter_outside ht z (r:=1/16) (by norm_num)
    refine (mul_le_mul hA hB (heat_nonneg ht _ _) (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_one_iff]
    rw [show 3*(1/16:ℝ)^2/(4*t) = 3/4*((1/16:ℝ)^2/t) by ring,hex]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hd.le]
  · intro y hy
    have hdist : (1/16:ℝ)≤‖y-z‖ := by simpa [mem_ball,dist_eq_norm] using hy
    have h1 : kernel t z y = peak d t * exp (-(‖y-z‖^2)/t) := by unfold kernel peak; ring
    rw [h1,show peak d t*exp (-(‖y-z‖^2)/t)*V=(peak d t*V)*exp (-(‖y-z‖^2)/t) by ring]
    refine (mul_le_mul_of_nonneg_right hA (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_one_iff]
    have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/16) hdist 2) ht.le
    rw [hex] at hh
    have h2 := mul_le_mul_of_nonneg_left hlog hd.le
    rw [neg_div]
    nlinarith only [hh,h2,mul_nonneg hd.le (log_nonneg (by norm_num : (1:ℝ)≤2)),mul_nonneg hd.le (sq_nonneg (1/(64*s)))]
-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
