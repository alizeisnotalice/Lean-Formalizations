module

public import EuclideanBallJN.WeakIntegral
public import EuclideanBallJN.GlobalLower

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

open Filter

theorem OscOn.meas_rep (hf : OscOn Q f) (hb : ∃ M, ∀ x, |f x| ≤ M) :
    ∃ g, Measurable g ∧ (∃ M, ∀ x, |g x| ≤ M) ∧ OscOn Q g ∧
      f =ᵐ[volume.restrict Q.region] g := by
  obtain ⟨M,hM⟩ := hb
  have hm := (hf Q (Subset.refl _)).1.aestronglyMeasurable
  obtain ⟨n,hn⟩ := exists_nat_gt M
  let g := fun x => clip n (hm.mk f x)
  have he : f =ᵐ[volume.restrict Q.region] g := by
    filter_upwards [hm.ae_eq_mk] with x hx
    have hh := abs_le.mp ((hM x).trans hn.le)
    simp only [g, ← hx, clip, min_eq_right hh.2, max_eq_right hh.1]
  refine ⟨g, (clip_lip n).continuous.measurable.comp hm.measurable_mk,
    ⟨n, fun x => clip_bound _ _⟩, ?_, he⟩
  intro B hsub
  have h : f =ᵐ[volume.restrict B.region] g := ae_mono (Measure.restrict_mono hsub le_rfl) he
  obtain ⟨hi,ho⟩ := hf B hsub
  have hm' : mean B f = mean B g := by rw [mean_eq, mean_eq, integral_congr_ae h]
  refine ⟨hi.congr h, ?_⟩
  have hosc : osc .one B f = osc .one B g := by
    rw [osc, osc, hm']
    simp only [mean_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  rwa [← hosc]

theorem RoughTail.congr {g : Point d → ℝ} {S : ℝ} (h : RoughTail Q g S)
    (he : f =ᵐ[volume.restrict Q.region] g) : RoughTail Q f S := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, fun u hu => le_trans (le_of_eq ?_) (ha u hu)⟩
  have hv : {x | u < |f x - a|} =ᵐ[volume.restrict Q.region] {x | u < |g x - a|} := by
    filter_upwards [he] with x hx
    simp [hx]
  have h1 := measure_congr hv
  rw [Measure.restrict_apply' Q.meas, Measure.restrict_apply' Q.meas, inter_comm _ Q.region,
    inter_comm _ Q.region] at h1
  rw [Ball.prob, Ball.prob, Measure.real, Measure.real, h1]

theorem global_rough (hd : 80 ≤ d) : RoughUpper .whole 1024 d := by
  intro Q f hf hn hb
  have hq := Q.pos
  let B : Ball d := ⟨Q.center, 64*Q.radius, by positivity⟩
  have hsub : Q.region ⊆ B.region := ball_subset_ball (show Q.radius ≤ 64*Q.radius by linarith)
  have ho : OscOn B f := fun P _ =>
    ⟨(hf P).integrable (by norm_num [Moment.power]), seminorm_unit_iff.mp hn P trivial⟩
  obtain ⟨g,hm,hb',hg,he⟩ := ho.meas_rep hb
  apply RoughTail.congr (g := g) _ (ae_mono (Measure.restrict_mono hsub le_rfl) he)
  let t := 2*Q.radius^2 / (d:ℝ)
  have hd' : (80:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 < (d:ℝ) := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hs : (d:ℝ)*t = 2*Q.radius^2 := mul_div_cancel₀ _ h0.ne'
  have hscale : (d:ℝ)*t ≤ B.radius^2/1024 := by
    change _ ≤ (64*Q.radius)^2/1024
    nlinarith [sq_nonneg Q.radius]
  have hk : Q.region ⊆ core B := by
    exact ball_subset_closedBall.trans
      (closedBall_subset_closedBall (show Q.radius ≤ 64*Q.radius/8 by linarith))
  obtain ⟨a,ha⟩ := median_exists ht B.center hm hb'
  refine ⟨a, ?_⟩
  intro u _
  let E := {y | u < |g y - a|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (by fun_prop : Measurable fun y => |g y - a|)
  have h1 := (heat_mono ht Q.center (inter_subset_inter_left E hk)).trans
    (core_tail (by omega) hg hm ht hscale ha u)
  refine (prob_le_heat Q ht hs (by omega) hE).trans
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith : 10*(d:ℝ)*8 ≤ (d:ℝ)^2) (exp_pos _).le

theorem global_orders :
    SharpOrder .whole .one globalRate ∧ SharpOrder .whole .two globalRate :=
  global_orders_of_upper (C := 1024) (by norm_num)
    ((eventually_ge_atTop 80).mono (fun _ hd => global_rough hd))

theorem global_one : SharpOrder .whole .one globalRate := global_orders.1

theorem global_two : SharpOrder .whole .two globalRate := global_orders.2

end EuclideanBallJN
