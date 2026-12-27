module

public import EuclideanBallJN.HeatBounds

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

theorem kernel_level (ht : 0 < t) (x : Point d) {a : ℝ} (ha : 0 < a) :
    {y | a < kernel t x y} = ball x (√(-log (a * (√(π*t))^d) * t)) := by
  ext y
  rw [mem_ofPred_eq, kernel, lt_div_iff₀ (by positivity),
    ← log_lt_iff_lt_exp (by positivity), lt_div_iff₀ ht, mem_ball, dist_eq_norm,
    lt_sqrt (norm_nonneg _)]
  constructor <;> intro h <;> linarith

theorem kernel_layer_total (ht : 0 < t) (x : Point d) :
    ∫ a : ℝ in Ioi 0, volume.real {y | a < kernel t x y} = 1 :=
  ((kernel_integrable ht x).integral_eq_integral_meas_lt
    (Eventually.of_forall fun y => (kernel_pos ht x y).le)).symm.trans (kernel_total ht x)

theorem heat_layers (ht : 0 < t) (x : Point d) (hE : MeasurableSet E) {b : ℝ}
    (h : ∀ r : ℝ, ∀ hr : 0 < r,
      (Ball.prob ⟨x, r, hr⟩ E) ≤ b) :
    heat t x E ≤ b := by
  have hi : IntegrableOn (fun a : ℝ => volume.real {y | a < kernel t x y}) (Ioi 0) := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans (kernel_layer_total ht x))
  rw [heat, (kernel_integrable ht x).restrict.integral_eq_integral_meas_lt
    (Eventually.of_forall fun y => (kernel_pos ht x y).le)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
    (hi.integrable.const_mul b) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [Measure.real, Measure.restrict_apply' hE, kernel_level ht x ha]
    generalize √(-log (a * (√(π*t))^d) * t) = r
    by_cases hr : 0 < r
    · let B : Ball d := ⟨x,r,hr⟩
      exact (div_le_iff₀ B.mass_pos).mp (h r hr)
    · simp [ball_eq_empty.mpr (le_of_not_gt hr)]
  · rw [integral_const_mul, kernel_layer_total ht x, mul_one]

theorem heat_local_layers (ht : 0 < t) (x : Point d) (hr : 0 < r) (hE : MeasurableSet E)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u : ℝ, ∀ hu : 0 < u, u ≤ r → (Ball.prob ⟨x,u,hu⟩ E) ≤ b) :
    heat t x E ≤ b + exp (d - r^2/(2*t)) := by
  have h0 : E ⊆ (E ∩ ball x r) ∪ (ball x r)ᶜ := fun y hy => by
    by_cases hx : y ∈ ball x r
    · exact Or.inl ⟨hy,hx⟩
    · exact Or.inr hx
  refine (heat_cover ht x (hE.inter measurableSet_ball) measurableSet_ball.compl h0).trans
    (add_le_add (heat_layers ht x (hE.inter measurableSet_ball) ?_) (heat_outside ht x hr))
  intro u hu
  let U : Ball d := ⟨x,u,hu⟩
  let R : Ball d := ⟨x,r,hr⟩
  rcases le_total u r with hl|hl
  · exact (U.prob_mono inter_subset_left).trans (h u hu hl)
  · have h1 : R.mass ≤ U.mass := measureReal_mono (ball_subset_ball hl) U.vfinite.ne
    refine (div_le_iff₀ U.mass_pos).mpr ?_
    refine (measureReal_mono (s₂ := R.region ∩ E) ?_
      ((measure_mono inter_subset_left).trans_lt R.vfinite).ne).trans
      (((div_le_iff₀ R.mass_pos).mp (h r hr le_rfl)).trans
        (mul_le_mul_of_nonneg_left h1 hb))
    exact fun _ hy => ⟨hy.2.2, hy.2.1⟩

theorem mirror_prob (B : Ball d) (z : Point d) (hc : B.center = (1/2:ℝ) • z)
    (E : Set (Point d)) : B.prob (mirror z E) = B.prob E := by
  have heq : B.region ∩ mirror z E = mirror z (B.region ∩ E) := by
    ext y
    have h : z-y-B.center = -(y-B.center) := by rw [hc]; module
    simp only [mirror, mem_inter_iff, Ball.region, mem_ball, mem_preimage, dist_eq_norm, h,
      norm_neg]
  rw [Ball.prob, heq, Ball.prob, Measure.real, Measure.real]
  have h : mirror z (B.region ∩ E) =
      Neg.neg ⁻¹' ((fun y => z + y) ⁻¹' (B.region ∩ E)) := by
    ext; simp only [mirror, mem_preimage, sub_eq_add_neg]
  rw [h, (Measure.measurePreserving_neg volume).measure_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding, measure_preimage_add]

theorem mirror_cross (hf : Integrable f (volume.restrict B.region))
    (ho : osc .one B f ≤ 1) (z : Point d) (hc : B.center = (1/2:ℝ) • z)
    (a : ℝ) (hE : ∀ x ∈ B.region, x ∈ E → a + 512 < f x)
    (hF : ∀ x ∈ B.region, x ∈ F → f x ≤ a) :
    B.prob (E ∩ mirror z F) ≤ 1/255 := by
  have hm := tail_markov (by norm_num : (0:ℝ) < 255) hf ho
  rcases le_total (mean B f) (a+256) with hl|hl
  · refine (B.prob_mono_on ?_).trans hm
    intro x hx hx'
    exact lt_of_lt_of_le (by linarith [hE x hx hx'.1] : 255 < f x - mean B f) (le_abs_self _)
  · refine (B.prob_mono inter_subset_right).trans ?_
    rw [mirror_prob B z hc]
    refine (B.prob_mono_on ?_).trans hm
    intro x hx hx'
    exact lt_of_lt_of_le (by linarith [hF x hx hx'] : 255 < -(f x - mean B f)) (neg_le_abs _)

end EuclideanBallJN
