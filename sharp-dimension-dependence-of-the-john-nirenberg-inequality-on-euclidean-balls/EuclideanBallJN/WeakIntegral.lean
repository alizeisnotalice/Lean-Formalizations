module

public import EuclideanBallJN.Interior
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}
open Filter Topology
open scoped Real

variable {x y z : Point d} {t T r : ℝ} {E F : Set (Point d)}

theorem weak_integral {μ : Measure (Point d)} [IsFiniteMeasure μ] {c P A : ℝ}
    (hc : 0 < c) (hP : c ≤ P) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ P)
    (hw : ∀ a : ℝ, 0 < a → μ.real {x | a < f x} ≤ A * a⁻¹) :
    (∫ x, f x ∂μ) ≤ μ.real univ * c + A * log (P / c) := by
  let U := Ioc 0 c
  let V := Ioc c P
  have hu : U ⊆ Ioi 0 := fun _ hx => hx.1
  have hv : V ⊆ Ioi 0 := fun _ hx => hc.trans hx.1
  have h0 : (0:ℝ) ∉ uIcc c P := by rw [uIcc_of_le hP]; exact fun hx => hc.not_ge hx.1
  have h1 : IntegrableOn (fun a : ℝ => a⁻¹) V :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp (intervalIntegrable_inv_iff.mpr
      (Or.inr h0))
  let g := U.indicator (fun _ => μ.real univ)
  let k := V.indicator (fun a => A * a⁻¹)
  have hg : Integrable g (volume.restrict (Ioi 0)) :=
    (IntegrableOn.integrable_indicator (integrableOn_const (by simp)) measurableSet_Ioc).restrict
  have hk : Integrable k (volume.restrict (Ioi 0)) :=
    (IntegrableOn.integrable_indicator (h1.integrable.const_mul A) measurableSet_Ioc).restrict
  rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall hn)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
    (hg.add hk) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    change μ.real {x | a < f x} ≤ g a + k a
    by_cases ha' : a ≤ c
    · have hU : a ∈ U := ⟨ha,ha'⟩
      have hV : a ∉ V := fun h => ha'.not_gt h.1
      unfold g k
      rw [indicator_of_mem hU, indicator_of_notMem hV, add_zero]
      exact measureReal_mono (subset_univ _)
    · have hU : a ∉ U := fun h => ha' h.2
      unfold g k
      rw [indicator_of_notMem hU, zero_add]
      by_cases h : a ≤ P
      · rw [indicator_of_mem (show a ∈ V from ⟨lt_of_not_ge ha',h⟩)]
        exact hw a ha
      · have he : {x | a < f x} = ∅ := eq_empty_of_forall_notMem fun x hx =>
          h (le_trans (le_of_lt hx) (hb x))
        rw [he, measureReal_empty, indicator_of_notMem (show a ∉ V from fun hv => h hv.2)]
  · simp only [Pi.add_apply]
    rw [integral_add hg hk]
    unfold g k
    rw [setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right hu, inter_eq_self_of_subset_right hv, setIntegral_const,
      smul_eq_mul, integral_const_mul]
    unfold U V
    rw [← intervalIntegral.integral_of_le hP, integral_inv h0, Real.volume_real_Ioc,
      sub_zero, max_eq_left hc.le, mul_comm c]

def peak (d : ℕ) (t : ℝ) := 1 / (√(π*t))^d

def edge (d : ℕ) (t : ℝ) := peak d t * exp (-(d:ℝ)/2)

theorem peak_pos (d : ℕ) (ht : 0 < t) : 0 < peak d t := by unfold peak; positivity

theorem edge_pos (d : ℕ) (ht : 0 < t) : 0 < edge d t := mul_pos (peak_pos d ht) (exp_pos _)

theorem kernel_edge (ht : 0 < t) (hs : d*t = 2*Q.radius^2) {y : Point d} (hy : y ∈ Q.region) :
    edge d t ≤ kernel t Q.center y := by
  have hu : ‖y-Q.center‖ < Q.radius := by rw [← dist_eq_norm]; exact hy
  rw [kernel, edge, peak, div_mul_eq_mul_div, one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  rw [le_div_iff₀ ht]
  nlinarith [norm_nonneg (y-Q.center)]

theorem volume_opt (B Q : Ball d) (ht : 0 < t) (hs : d*t = 2*Q.radius^2) :
    exp (-(B.radius^2)/t) * B.mass ≤ exp (-(d:ℝ)/2) * Q.mass := by
  have hq := Q.pos
  have hb := B.pos
  rw [B.mass_eq, Q.mass_eq, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (unitBall d).mass_pos.le
  rw [← exp_log (pow_pos hb d), ← exp_log (pow_pos hq d), ← exp_add, ← exp_add,
    exp_le_exp, log_pow, log_pow]
  have h1 := log_le_sub_one_of_pos (pow_pos (div_pos hb hq) 2)
  rw [log_pow, log_div hb.ne' hq.ne', div_pow] at h1
  norm_num at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Q.radius)
  rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')] at h2
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  linarith only [h2, hs, congrArg (fun a => a * log B.radius) hs,
    congrArg (fun a => a * log Q.radius) hs]

theorem kernel_weak (Q : Ball d) (ht : 0 < t) (hs : d*t = 2*Q.radius^2) {a : ℝ} (ha : 0 < a) :
    volume.real {y | a < kernel t Q.center y} ≤ edge d t * Q.mass * a⁻¹ := by
  rw [kernel_level ht Q.center ha, ← div_eq_mul_inv, le_div_iff₀ ha]
  let r := √(-log (a * (√(π*t))^d) * t)
  change volume.real (ball Q.center r) * a ≤ _
  by_cases hr : 0 < r
  · let B : Ball d := ⟨Q.center,r,hr⟩
    have h1 : 0 < -log (a * (√(π*t))^d) * t := sqrt_pos.mp hr
    have he : exp (-(B.radius^2)/t) = a * (√(π*t))^d := by
      change exp (-(r^2)/t) = _
      unfold r
      rw [sq_sqrt h1.le, neg_mul_eq_neg_mul, neg_neg, mul_div_cancel_right₀ _ ht.ne',
        exp_log (by positivity)]
    have h0 := volume_opt B Q ht hs
    rw [he] at h0
    rw [edge, peak, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    change B.mass * a * _ ≤ _
    linarith
  · rw [ball_eq_empty.mpr (le_of_not_gt hr), measureReal_empty, zero_mul]
    exact mul_nonneg (edge_pos d ht).le Q.mass_pos.le

theorem edge_mass (Q : Ball d) (ht : 0 < t) (hs : d*t = 2*Q.radius^2) (hd : 16 ≤ d) :
    1 ≤ (10*d:ℝ) * (edge d t * Q.mass) := by
  let B : Ball d := ⟨Q.center,4*Q.radius,by have := Q.pos; positivity⟩
  let c := peak d t * exp (-4*d)
  have hp := peak_pos d ht
  have hc : 0 < c := mul_pos hp (exp_pos _)
  have hcp : c ≤ peak d t := mul_le_of_le_one_right hp.le
    (exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hw : heat t Q.center B.region ≤ B.mass*c + (edge d t * Q.mass)*log (peak d t/c) := by
    have hw' := weak_integral hc hcp ((kernel_integrable ht Q.center).restrict (s := B.region))
      (fun _ => (kernel_pos ht _ _).le) (kernel_bound ht _) (A := edge d t * Q.mass)
      (fun a ha => le_trans (b := volume.real {y | a < kernel t Q.center y})
        (by
          rw [Measure.real, Measure.restrict_apply' B.meas, kernel_level ht _ ha]
          exact measureReal_mono inter_subset_left measure_ball_lt_top.ne)
        (kernel_weak Q ht hs ha))
    simpa only [heat, Ball.mass, Measure.real, Measure.restrict_apply_univ] using hw'
  have hl : log (peak d t/c) = 4*d := by
    rw [log_div hp.ne' hc.ne']
    unfold c
    rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
    ring
  have hM : B.mass*c ≤ edge d t * Q.mass := by
    have hm : B.mass = (4:ℝ)^d * Q.mass := by
      rw [B.mass_eq, Q.mass_eq]
      change (4*Q.radius)^d * _ = _
      rw [mul_pow, mul_assoc]
    rw [hm, edge]
    unfold c
    have hex : (4:ℝ)^d * exp (-4*d) ≤ exp (-(d:ℝ)/2) := by
      rw [← exp_log (show (0:ℝ)<4^d by positivity), log_pow, ← exp_add, exp_le_exp]
      nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [mul_le_mul_of_nonneg_left hex (mul_pos hp Q.mass_pos).le]
  have h0 : heat t Q.center (ball Q.center (4*Q.radius))ᶜ ≤ 1/2 := by
    refine (heat_outside ht _ (by linarith [Q.pos] : 0 < 4*Q.radius)).trans ?_
    rw [show (4*Q.radius)^2/(2*t) = 4*d by rw [div_eq_iff (by positivity)]; linarith,
      ← neg_sub, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (4*d-(d:ℝ))])
  have h1 := heat_compl ht Q.center B.meas
  change heat t Q.center B.regionᶜ ≤ 1/2 at h0
  rw [hl] at hw
  nlinarith only [h1, h0, hM, hw,
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ d by linarith)
      (mul_pos (edge_pos d ht) Q.mass_pos).le]

theorem prob_le_heat (Q : Ball d) (ht : 0 < t) (hs : d*t = 2*Q.radius^2) (hd : 16 ≤ d)
    (hE : MeasurableSet E) : Q.prob E ≤ (10*d:ℝ) * heat t Q.center (Q.region ∩ E) := by
  have hv : volume (Q.region ∩ E) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt Q.vfinite).ne
  have h1 : volume.real (Q.region ∩ E) * edge d t ≤ heat t Q.center (Q.region ∩ E) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hv) (kernel_integrable ht _).integrableOn
      (Q.meas.inter hE) (fun _ hy => kernel_edge ht hs hy.1)
  rw [Ball.prob, div_le_iff₀ Q.mass_pos]
  have h2 := mul_le_mul_of_nonneg_left (edge_mass Q ht hs hd) (measureReal_nonneg
    (μ := volume) (s := Q.region ∩ E))
  linarith only [h2, mul_le_mul_of_nonneg_right h1
    (show 0 ≤ 10*(d:ℝ)*Q.mass by have := Q.mass_pos; positivity)]

end EuclideanBallJN
