module

public import EuclideanBallJN.Interior
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
open MeasureTheory Set Metric Real Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace EuclideanBallJN.PaperV2
variable {d : ℕ} {t r s : ℝ} {Q : Ball d} {z : Point d} {f : Point d → ℝ}

/-- Gaussian with mean z and covariance (t/2)I, in its Euclidean Lebesgue density form. -/
def gaussian (z : Point d) (t : ℝ) : Measure (Point d) :=
  volume.withDensity (fun y => ENNReal.ofReal (kernel t z y))

theorem gaussian_real (z : Point d) (ht : 0 < t) (E : Set (Point d)) :
    (gaussian z t).real E = heat t z E := by
  rw [gaussian,withDensity_real_apply',heat]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => (kernel_pos ht z y).le)
    (kernel_cont ht z).aestronglyMeasurable).symm

/-- The paper's gamma_{z,s} conditioned on the open ball B(z,2s). -/
def conditioned (z : Point d) (s : ℝ) : Measure (Point d) :=
  cond (gaussian z (2*s^2/(d:ℝ))) (ball z (2*s))

private theorem sharper_outside (ht : 0 < t) (x : Point d) (hr : 0 < r) :
    heat t x (ball x r)ᶜ ≤ exp ((d:ℝ)/2 - r^2/(2*t)) := by
  let C := exp ((d:ℝ)/2 - r^2/(2*t))
  have ht' : 0 < 2*t := by positivity
  have hK (y : Point d) (hy : y ∈ (ball x r)ᶜ) : kernel t x y ≤ C * kernel (2*t) x y := by
    have hy' : r ≤ ‖y-x‖ := by simpa [mem_ball, dist_eq_norm] using hy
    rw [kernel_ratio ht (show t ≤ 2*t by linarith) x y x]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (kernel_pos ht' _ _).le
    rw [mul_div_cancel_right₀ _ ht.ne',
      show -(‖y-x‖^2)/t + ‖y-x‖^2/(2*t) = -(‖y-x‖^2)/(2*t) by ring]
    rw [sub_eq_add_neg ((d:ℝ)/2), ← neg_div]
    apply add_le_add
    · exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    · exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hr.le hy' _)) ht'.le
  have h0 : 0 < C := exp_pos _
  refine (setIntegral_mono_on (kernel_integrable ht _).integrableOn
    ((kernel_integrable ht' _).const_mul C).integrableOn measurableSet_ball.compl hK).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right h0.le (heat_le_one ht' _ _)


theorem retained (hd : 16 ≤ d) (hs : 0 < s) (z : Point d) :
    3/4 ≤ heat (2*s^2/(d:ℝ)) z (ball z (2*s)) := by
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have h0 : 0 < 2*s^2/(d:ℝ) := by positivity
  have h := sharper_outside h0 z (show 0 < 2*s by positivity)
  have he : (2*s)^2/(2*(2*s^2/(d:ℝ))) = d := by field_simp
  rw [he,show (d:ℝ)/2-d= -((d:ℝ)/2) by ring,exp_neg,← one_div] at h
  have h4 : 4 ≤ exp ((d:ℝ)/2) := by linarith [Real.add_one_le_exp ((d:ℝ)/2)]
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) h4
  linarith [heat_compl h0 z (measurableSet_ball (x:=z) (ε:=2*s))]

theorem conditioned_real (E : Set (Point d)) (hd : 16 ≤ d) (hs : 0 < s) :
    (conditioned z s).real E =
    heat (2*s^2/(d:ℝ)) z (ball z (2*s) ∩ E) / heat (2*s^2/(d:ℝ)) z (ball z (2*s)) := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht : 0 < 2*s^2/(d:ℝ) := by positivity
  rw [conditioned,Measure.real,cond_apply measurableSet_ball,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [← Measure.real,← Measure.real,gaussian_real _ ht,gaussian_real _ ht]
  ring

theorem conditioned_probability (hd : 16 ≤ d) (hs : 0 < s) :
    IsProbabilityMeasure (conditioned z s) := by
  have h := retained hd hs z
  rw [← gaussian_real] at h
  · exact cond_isProbabilityMeasure_of_finite (by intro hz; simp [Measure.real,hz] at h; linarith)
        (by intro hz; simp [Measure.real,hz] at h; linarith)
  · have : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity

/-- Genuine normalized Gaussian about a near median, on the paper's specific ball and time. -/
theorem conditioned_median_tail (hd : 16 ≤ d) (hs : 0 < s)
    (hsub : ball z (64*s) ⊆ Q.region) (ho : OscOn Q f) (hm : Measurable f)
    {a : ℝ} (ha : NearMedian (2*s^2/(d:ℝ)) z f a) (u : ℝ) :
    (conditioned z s).real {x | u < |f x-a|} ≤ 16*exp (-u/1024) := by
  let B : Ball d := ⟨z,64*s,by positivity⟩
  have hb : OscOn B f := fun C hC => ho C (hC.trans hsub)
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht : 0 < 2*s^2/(d:ℝ) := by positivity
  have hscale : (d:ℝ)*(2*s^2/(d:ℝ)) ≤ B.radius^2/1024 := by dsimp [B]; field_simp; nlinarith [sq_nonneg s]
  have hi := core_tail hd hb hm ht hscale ha u
  have hcore : ball z (2*s) ⊆ core B := (ball_subset_closedBall.trans (closedBall_subset_closedBall (show 2*s ≤ (64*s)/8 by linarith)))
  have hret := retained hd hs z
  rw [conditioned_real _ hd hs,div_le_iff₀ (by linarith : 0 < heat (2*s^2/(d:ℝ)) z (ball z (2*s)))]
  refine (heat_mono ht z (inter_subset_inter hcore (Subset.refl _))).trans (hi.trans ?_)
  have hh := mul_le_mul_of_nonneg_left (show 1/2 ≤ heat (2*s^2/(d:ℝ)) z (ball z (2*s)) by linarith) (show 0 ≤ 16*exp (-u/1024) by positivity)
  linarith only [hh]


theorem exp_firstMoment {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {X : α → ℝ} {a : ℝ} (hi : Integrable X P)
    (h : ∀ u : ℝ, 0 < u → P.real {x | u < |X x-a|} ≤ 16*exp (-u/1024)) :
    (∫ x, |X x-a| ∂P) ≤ 16384 := by
  have hi' : Integrable (fun x => |X x-a|) P := (hi.sub (integrable_const a)).abs
  rw [hi'.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => abs_nonneg _)]
  have ha : (-1/1024:ℝ) < 0 := by norm_num
  have hh := (integrableOn_exp_mul_Ioi ha 0).const_mul (16:ℝ)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg) hh ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    convert h u hu using 1 <;> ring_nf
  · rw [integral_const_mul,integral_exp_mul_Ioi ha]; norm_num

theorem interior_conditional (hd : 16 ≤ d) (hs : 0 < s)
    (hsub : ball z (64*s) ⊆ Q.region) (ho : OscOn Q f) (hm : Measurable f)
    (hb : ∃ M, ∀ y, |f y| ≤ M) :
    let P := conditioned z s
    let m := ∫ x, f x ∂P
    (∀ u : ℝ, 0 < u → P.real {x | u < |f x - m|} ≤ (16*exp 16)*exp (-u/1024)) ∧
    (∫ x, |f x-m| ∂P) ≤ 32768 := by
  dsimp only
  let P := conditioned z s
  letI : IsProbabilityMeasure P := conditioned_probability hd hs
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨a,ha⟩ := median_exists (show 0 < 2*s^2/(d:ℝ) by positivity) z hm hb
  have ht := conditioned_median_tail hd hs hsub ho hm ha
  obtain ⟨M,hM⟩ := hb
  have hi : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hM y)
  have hmoment := exp_firstMoment hi (fun u _ => ht u)
  let m := ∫ x, f x ∂P
  have hshift : |m-a| ≤ 16384 := by
    have hh : (∫ x, f x-a ∂P) = m-a := by rw [integral_sub hi (integrable_const _)]; simp [m]
    rw [← hh]
    exact abs_integral_le_integral_abs.trans hmoment
  constructor
  · intro u _
    have sub : {x | u < |f x-m|} ⊆ {x | u-16384 < |f x-a|} := by
      intro x hx
      change u < |f x-m| at hx
      change u-16384 < |f x-a|
      have htri := abs_sub_le (f x) a m
      rw [abs_sub_comm a] at htri
      linarith
    exact (measureReal_mono (μ:=P) sub).trans ((ht (u-16384)).trans_eq (by rw [mul_assoc,←exp_add]; congr 2; ring))
  · have hle : (∫ x, |f x-m| ∂P) ≤ ∫ x, (|f x-a|+|a-m|) ∂P :=
      integral_mono (hi.sub (integrable_const _)).abs ((hi.sub (integrable_const _)).abs.add (integrable_const _)) (fun x => abs_sub_le (f x) a m)
    have haI : Integrable (fun x => |f x - a|) P := (hi.sub (integrable_const a)).abs
    rw [integral_add haI (integrable_const |a-m|),integral_const,probReal_univ,one_smul,abs_sub_comm a] at hle
    change (∫ x, |f x-m| ∂P) ≤ 32768
    linarith only [hle,hmoment,hshift]

-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
