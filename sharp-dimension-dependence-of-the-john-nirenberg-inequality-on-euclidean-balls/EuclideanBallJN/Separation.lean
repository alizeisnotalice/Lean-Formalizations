module

public import EuclideanBallJN.HeatLayers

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

def OscOn (Q : Ball d) (f : Point d → ℝ) : Prop :=
  ∀ B : Ball d, B.region ⊆ Q.region →
    Integrable f (volume.restrict B.region) ∧ osc .one B f ≤ 1

theorem Ball.window (hx : dist x Q.center ≤ Q.radius/2) (hy : dist x y ≤ Q.radius/2)
    (hr : 0 < r) (hu : r ≤ Q.radius/4) :
    (Ball.mk ((1/2:ℝ) • (y+x)) r hr).region ⊆ Q.region := by
  have hm := dist_midpoint_left (𝕜 := ℝ) x y
  rw [midpoint_eq_smul_add, add_comm x y, invOf_eq_inv, ← one_div,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hm
  exact Metric.ball_subset_ball' (by
    change r + dist ((1/2:ℝ) • (y+x)) Q.center ≤ Q.radius
    linarith [dist_triangle ((1/2:ℝ) • (y+x)) x Q.center])

theorem heat_decay (hd : 16 ≤ d) (ht : 0 < t) (h : 64 * d*t ≤ r^2) :
    exp (d - r^2/(2*t)) ≤ 1/128 := by
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (32:ℝ)*d ≤ r^2/(2*t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [← neg_sub, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (r^2/(2*t)-d)])

theorem heat_cross (hd : 16 ≤ d) (hf : OscOn Q f)
    (ht : 0 < t) (hT : d*t ≤ Q.radius^2/1024) (hx : dist x Q.center ≤ Q.radius/2)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (a : ℝ)
    (he : ∀ u ∈ Q.region, u ∈ E → a + 512 < f u)
    (hl : ∀ u ∈ Q.region, u ∈ F → f u ≤ a) :
    heat t x E * heat t x F ≤ 1/32 := by
  let R := Q.radius
  have hr : 0 < R := Q.pos
  have ht2 : 0 < 2*t := by positivity
  let G (y : Point d) := heat (t/2) ((1/2:ℝ) • (y+x)) (E ∩ mirror (y+x) F)
  have hgood (y : Point d) (hy : y ∈ ball x (R/2)) : G y ≤ 1/64 := by
    have hxy : dist x y ≤ Q.radius/2 := (dist_comm _ _).le.trans (mem_ball.mp hy).le
    refine (heat_local_layers (half_pos ht) _ (show 0 < R/4 by positivity)
      (hE.inter (mirror_meas _ hF)) (by norm_num : (0:ℝ) ≤ 1/255) ?_).trans ?_
    · intro u hu hu'
      have hsub := Ball.window hx hxy hu hu'
      obtain ⟨hi,ho⟩ := hf _ hsub
      exact mirror_cross hi ho _ rfl a (fun v hv => he v (hsub hv)) (fun v hv => hl v (hsub hv))
    · have he' := heat_decay (r := R/4) hd (half_pos ht)
        (by unfold R; nlinarith [sq_nonneg Q.radius])
      linarith
  let D := (ball x (R/2))ᶜ
  have hD : MeasurableSet D := measurableSet_ball.compl
  have hi := kernel_integrable ht2 x
  rw [heat_product ht x E hF]
  conv_lhs =>
    rw [← integral_add_right_eq_self _ x]
    simp only [add_sub_cancel_right]
  change (∫ y, kernel (2*t) x y * G y) ≤ _
  let M := fun y => kernel (2*t) x y * (1/64) + D.indicator (kernel (2*t) x) y
  have hm : Integrable M := (hi.mul_const _).add (hi.indicator hD)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y =>
    mul_nonneg (kernel_pos ht2 _ _).le (heat_nonneg (half_pos ht) _ _)) hm ?_).trans ?_
  · refine Eventually.of_forall fun y => ?_
    have hk := (kernel_pos ht2 x y).le
    change kernel (2*t) x y * G y ≤ kernel (2*t) x y * (1/64) + D.indicator _ y
    by_cases hy : y ∈ ball x (R/2)
    · rw [indicator_of_notMem (show y ∉ D from fun h => h hy), add_zero]
      exact mul_le_mul_of_nonneg_left (hgood y hy) hk
    · rw [indicator_of_mem (show y ∈ D from hy)]
      exact (mul_le_of_le_one_right hk (heat_le_one (half_pos ht) _ _)).trans
        (le_add_of_nonneg_left (by positivity))
  · unfold M
    rw [integral_add (hi.mul_const _) (hi.indicator hD), integral_mul_const,
      kernel_total ht2, integral_indicator hD]
    have hbad : heat (2*t) x D ≤ 1/128 :=
      (heat_outside ht2 x (half_pos hr)).trans
        (heat_decay hd ht2 (by unfold R; nlinarith [sq_nonneg Q.radius]))
    unfold heat at hbad
    linarith

/-- At every interior space-time point, a gap of 512 sends mass
at most one half to mass at most one sixteenth. -/
theorem heat_separation (hd : 16 ≤ d) (hf : OscOn Q f)
    (ht : 0 < t) (hT : d*t ≤ Q.radius^2/1024) (hx : dist x Q.center ≤ Q.radius/2)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (a : ℝ)
    (he : ∀ u ∈ Q.region, u ∈ E → a + 512 < f u)
    (hl : ∀ u ∈ Q.region, u ∉ F → f u ≤ a)
    (h : heat t x F ≤ 1/2) : heat t x E ≤ 1/16 := by
  have h1 := heat_cross hd hf ht hT hx hE hF.compl a he hl
  have h2 : 1/2 ≤ heat t x Fᶜ := by linarith [heat_compl ht x hF]
  nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (heat_nonneg ht x E)]

end EuclideanBallJN
