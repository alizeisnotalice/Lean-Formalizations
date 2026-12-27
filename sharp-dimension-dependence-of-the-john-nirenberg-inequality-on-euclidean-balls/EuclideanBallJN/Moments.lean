module

public import EuclideanBallJN.Geometry
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

theorem mean_le_of_tail {a K : ℝ} (ha : 0 < a) (hi : Integrable f B.law)
    (hp : ∀ᵐ z ∂B.law, 0 ≤ f z)
    (h : ∀ t : ℝ, 0 < t → B.prob {x | t < f x} ≤ K * exp (-a*t)) :
    mean B f ≤ K / a := by
  rw [← B.law_integral, hi.integral_eq_integral_meas_lt hp]
  have ha' := neg_neg_of_pos ha
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => measureReal_nonneg))
    ((integrableOn_exp_mul_Ioi ha' 0).integrable.const_mul K) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [B.law_real]
    exact h t ht
  · simp only [integral_const_mul, integral_exp_mul_Ioi ha' 0, mul_zero, exp_zero]
    exact le_of_eq (by ring)

theorem Ball.memLp_of_continuous (B : Ball d) (hf : Continuous f) {q : ℝ≥0∞} :
    MemLp f q (volume.restrict B.region) := by
  obtain ⟨C, h⟩ := (isCompact_closedBall B.center B.radius).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem B.meas).mono fun _ hx => h _ (ball_subset_closedBall hx))

theorem Ball.integrable_law (B : Ball d) (hf : Continuous f) : Integrable f B.law :=
  memLp_one_iff_integrable.mp (Ball.mem_law (B.memLp_of_continuous hf))

theorem inner_sq_mean [NeZero d] {e : Point d} (he : ‖e‖ ≤ 1) :
    mean (unitBall d) (fun z => (inner ℝ z e)^2) ≤ 4 / d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  rw [show 4 / (d:ℝ) = 2 / (d/2:ℝ) by ring]
  apply mean_le_of_tail (by positivity) ((unitBall d).integrable_law (by fun_prop))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  intro t ht
  refine le_trans ((unitBall d).prob_mono (F := {z | √t ≤ |inner ℝ z e|}) ?_)
    ((cap_abs he (sqrt_nonneg t)).trans ?_)
  · intro z hz
    exact (Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; exact le_of_lt hz⟩)
  · rw [sq_sqrt ht.le]
    exact le_of_eq (by ring_nf)

theorem radial_sq_mean (d : ℕ) [NeZero d] :
    mean (unitBall d) (fun z => (1 - ‖z‖^2)^2) ≤ 2 / d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  have h0 : ∀ᵐ z ∂(unitBall d).law, 0 ≤ 1 - ‖z‖^2 := by
    filter_upwards [(unitBall d).ae_region] with z hz
    nlinarith [mem_unit.mp hz, norm_nonneg z]
  have hi := (unitBall d).integrable_law (f := fun z => 1 - ‖z‖^2) (by fun_prop)
  refine le_trans (b := mean (unitBall d) (fun z => 1 - ‖z‖^2)) ?_ ?_
  · rw [← Ball.law_integral, ← Ball.law_integral]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    filter_upwards [h0] with z hz
    nlinarith [sq_nonneg ‖z‖]
  · rw [show 2 / (d:ℝ) = 1 / (d/2:ℝ) by ring]
    apply mean_le_of_tail (by positivity) hi h0
    intro t _
    refine le_trans ((unitBall d).prob_mono (F := {z | t ≤ 1 - ‖z‖^2})
      (fun z hx => show t ≤ 1 - ‖z‖^2 from le_of_lt hx)) ((radial_tail d t).trans ?_)
    exact le_of_eq (by ring_nf)

/-- Integrate a continuous bound on the good set and a constant on the exceptional set. -/
theorem mean_exception {g : Point d → ℝ} {E : Set (Point d)} {K : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x)
    (hE : MeasurableSet E) (hk : ∀ x ∈ B.region, f x ≤ K)
    (h : ∀ x ∈ B.region, x ∉ E → f x ≤ g x) :
    mean B f ≤ mean B g + K * B.prob E := by
  rw [← B.law_integral, ← B.law_integral, ← B.law_real]
  have hi := B.integrable_law hg
  have hj : Integrable (E.indicator fun _ => K) B.law := (integrable_const _).indicator hE
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall hf) (hi.add hj) ?_) ?_
  · filter_upwards [B.ae_region] with x hx
    simp only [Pi.add_apply]
    by_cases he : x ∈ E
    · rw [indicator_of_mem he]
      exact (hk x hx).trans (le_add_of_nonneg_left (hgn _))
    · rw [indicator_of_notMem he, add_zero]
      exact h x hx he
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm K]

theorem mean_add (B : Ball d) {g : Point d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean B (fun x => f x + g x) = mean B f + mean B g := by
  simp only [← Ball.law_integral]
  exact integral_add (B.integrable_law hf) (B.integrable_law hg)

def sqEnvelope (u e : Point d) (z : Point d) :=
  (d:ℝ) * (100 * (inner ℝ z u)^2 + 100 * (inner ℝ z e)^2 + 100 * (1 - ‖z‖^2)^2)

theorem sqEnvelope_mean [NeZero d] {u e : Point d} (hu : ‖u‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    mean (unitBall d) (sqEnvelope u e) ≤ 1000 := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  unfold sqEnvelope
  rw [mean_smul, mean_add _ (by fun_prop) (by fun_prop),
    mean_add _ (by fun_prop) (by fun_prop), mean_smul, mean_smul, mean_smul]
  calc
    _ ≤ (d:ℝ) * (100 * (4/d) + 100 * (4/d) + 100 * (2/d)) := by
      gcongr
      · exact inner_sq_mean hu
      · exact inner_sq_mean he
      · exact radial_sq_mean d
    _ = 1000 := by field_simp; ring

end EuclideanBallJN
