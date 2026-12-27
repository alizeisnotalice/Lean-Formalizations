module

public import EuclideanBallJN.GlobalUpper

@[expose] public section
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal
noncomputable section
namespace EuclideanBallJN.PaperV2
variable {d : ℕ}

private theorem bounded_rate (hd : 80 ≤ d)
    (Q : Ball d) (f : Point d → ℝ) (hf : space .whole .one Q f)
    (hn : seminorm .whole .one Q f ≤ 1) (hb : ∃ M, ∀ x, |f x| ≤ M)
    (t : ℝ) (ht : 0 < t) :
    tail Q f t ≤ 2*√(d:ℝ)*exp (-t/16384) := by
  have hdim : (80:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  obtain ⟨a,ha⟩ := global_rough hd Q f hf hn hb
  have hm := seminorm_unit_iff.mp hn Q (tested_self _ _)
  have bound := Q.prob_le_one {x | t < |f x-mean Q f|}
  change tail Q f t ≤ 1 at bound
  have hpos : 0 ≤ tail Q f t := div_nonneg measureReal_nonneg Q.mass_pos.le
  have hx : 0 ≤ 2*√(d:ℝ)*exp (-t/16384) := by positivity
  by_cases h4 : 4 ≤ t
  · have hu := (tail_recenter h4 a hf.integrable hm).trans
          (mul_le_mul_of_nonneg_left (ha (t/4) (by positivity)) (by norm_num : (0:ℝ) ≤ 2))
    change tail Q f t ≤ 2*((d:ℝ)^2*exp (-(t/4)/1024)) at hu
    have hq := pow_le_pow_left₀ hpos bound 3
    have h4' : (tail Q f t)^4 ≤ tail Q f t := by nlinarith [mul_le_mul_of_nonneg_left hq hpos]
    have exp4 : (exp (-t/16384))^4 = exp (-(t/4)/1024) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hr : (2*√(d:ℝ)*exp (-t/16384))^4 = 16*(d:ℝ)^2*exp (-(t/4)/1024) := by
      rw [mul_pow,mul_pow,exp4,show (√(d:ℝ))^4 = ((√(d:ℝ))^2)^2 by ring,Real.sq_sqrt hd0]; ring
    apply le_of_not_gt; intro h'
    have hh := pow_lt_pow_left₀ h' hx (by norm_num : 4 ≠ 0)
    rw [hr] at hh
    nlinarith only [hh,h4',hu,mul_nonneg (sq_nonneg (d:ℝ)) (exp_pos (-(t/4)/1024)).le]
  · have hex := Real.add_one_le_exp (-t/16384)
    have hs : 1 ≤ √(d:ℝ) := (le_sqrt (by norm_num) hd0).mpr (by linarith)
    apply bound.trans
    nlinarith [mul_le_mul_of_nonneg_right hs (exp_pos (-t/16384)).le]

/-- Upper direction of manuscript Remark 5.2. Inputs need not be bounded. -/
theorem rate_upper (hd : 80 ≤ d) :
    ∀ (Q : Ball d) (f : Point d → ℝ), space .whole .one Q f →
      seminorm .whole .one Q f ≤ 1 → ∀ t : ℝ, 0 < t →
      tail Q f t ≤ 2*√(d:ℝ)*exp (-t/32768) := by
  intro Q f hf hn t ht
  refine limit_tail (a := fun n x => clip n (f x)) (fun x => clip_tendsto (f x))
    (mean_clip_limit hf.integrable) t ?_
  intro n
  let g (x : Point d) := clip n (f x)
  have hg : space .whole .one Q g := hf.clip_mem' n
  have hs : seminorm .whole .one Q (fun x => (1/2 : ℝ) * g x) ≤ 1 := by
    apply seminorm_unit_iff.mpr
    intro B hB
    have hi : Integrable f (volume.restrict B.region) :=
      memLp_one_iff_integrable.mp (hf.at_ball hB)
    have hh : osc .one B g ≤ 2 * osc .one B f := osc_clip hi n
    have hh' := seminorm_unit_iff.mp hn B hB
    simp only [osc, mean_smul, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    change 1/2 * osc .one B g ≤ 1
    linarith
  have hb : ∃ A : ℝ, ∀ x, |(1/2 : ℝ) * g x| ≤ A := by
    refine ⟨n, fun x => ?_⟩
    rw [abs_mul, abs_of_pos (show 0 < (1/2 : ℝ) by norm_num)]
    have h₁ : |g x| ≤ n := clip_bound _ _
    linarith [abs_nonneg (g x)]
  have he := bounded_rate hd Q _ (hg.const_mul (1/2)) hs hb (t/2) (by positivity)
  rw [show -(t/2) / 16384 = -t/32768 by ring] at he
  refine le_trans (Q.prob_mono ?_) he
  intro x hx
  change t < |g x - mean Q g| at hx
  change t/2 < |1/2 * g x - mean Q (fun y => 1/2 * g y)|
  rw [mean_smul, ← mul_sub, abs_mul, abs_of_pos (show 0 < (1/2 : ℝ) by norm_num)]
  linarith


-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
