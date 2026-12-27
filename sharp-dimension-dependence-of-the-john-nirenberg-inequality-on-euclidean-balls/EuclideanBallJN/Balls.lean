module

public import EuclideanBallJN.Basic

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

theorem Ball.vpos (B : Ball d) : 0 < volume B.region :=
  Metric.measure_ball_pos _ _ B.pos

theorem Ball.vfinite (B : Ball d) : volume B.region < ∞ := measure_ball_lt_top

theorem Ball.mass_pos (B : Ball d) : 0 < B.mass :=
  ENNReal.toReal_pos B.vpos.ne' B.vfinite.ne

instance (B : Ball d) : IsFiniteMeasure (volume.restrict B.region) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact B.vfinite⟩

theorem Ball.meas (B : Ball d) : MeasurableSet B.region := measurableSet_ball

theorem Ball.prob_le_one (B : Ball d) (E : Set (Point d)) : B.prob E ≤ 1 :=
  (div_le_one B.mass_pos).2 (measureReal_mono inter_subset_left B.vfinite.ne)

theorem Ball.prob_mono (B : Ball d) {E F : Set (Point d)} (h : E ⊆ F) :
    B.prob E ≤ B.prob F :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_right _ h)
    ((measure_mono inter_subset_left).trans_lt B.vfinite).ne) B.mass_pos.le

theorem mean_eq (B : Ball d) (f : Point d → ℝ) :
    mean B f = (∫ x in B.region, f x ∂volume) / B.mass := by
  rw [mean, setAverage_eq, smul_eq_mul, div_eq_inv_mul, Ball.mass]

theorem mean_smul (B : Ball d) (a : ℝ) (f : Point d → ℝ) :
    mean B (fun x => a * f x) = a * mean B f := by
  rw [mean_eq, integral_const_mul, mean_eq, mul_div_assoc]

theorem mean_nonneg (B : Ball d) {g : Point d → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ mean B g := by
  rw [mean_eq]
  exact div_nonneg (integral_nonneg hg) B.mass_pos.le

theorem tested_self (s : Domain) (Q : Ball d) : tests s Q Q := by
  cases s
  · exact Subset.rfl
  · exact trivial

theorem space.at_ball (hf : space s p Q f) (hB : tests s Q B) :
    MemLp f p.power (volume.restrict B.region) := by
  cases s with
  | parent =>
    change B.region ⊆ Q.region at hB
    exact MemLp.mono_measure (Measure.restrict_mono hB le_rfl) hf
  | whole => exact hf B

theorem space.integrable (hf : space s p Q f) :
    Integrable f (volume.restrict Q.region) :=
  (hf.at_ball (tested_self _ _)).integrable (by cases p <;> simp [Moment.power])

theorem space.first (hf : space s .two Q f) : space s .one Q f := by
  cases s with
  | parent => exact MemLp.mono_exponent (q := 2) (p := 1) hf (by norm_num)
  | whole => exact fun B => MemLp.mono_exponent (q := 2) (p := 1) (hf B) (by norm_num)

theorem mean_sq_sub (hf : MemLp f 2 (volume.restrict B.region)) (a : ℝ) :
    mean B (fun x => (f x - a)^2) =
    mean B (fun x => f x ^ 2) - 2*a*mean B f + a^2 := by
  have hi := hf.integrable (by norm_num)
  simp only [mean_eq]
  simp_rw [show ∀ x, (f x - a)^2 = f x^2 - 2*a*f x + a^2 from fun x => by ring]
  rw [integral_add (f := fun x => f x ^ 2 - 2*a*f x) (g := fun _ => a^2)
      (hf.integrable_sq.sub (hi.const_mul (2*a))) (integrable_const _),
    integral_sub hf.integrable_sq (hi.const_mul (2*a)), integral_const_mul, integral_const,
    smul_eq_mul, show (volume.restrict B.region).real univ = B.mass by
      simp [Measure.real, Ball.mass]]
  field_simp [B.mass_pos.ne']


theorem mean_sq_le (hf : MemLp f 2 (volume.restrict B.region)) :
    (mean B f)^2 ≤ mean B (fun x => f x^2) := by
  have h := mean_nonneg B (g := fun x => (f x - mean B f)^2) (fun x => sq_nonneg _)
  rw [mean_sq_sub hf] at h
  nlinarith

theorem osc_two_sq_le (hf : MemLp f 2 (volume.restrict B.region)) (a : ℝ) :
    (osc .two B f)^2 ≤ mean B (fun x => (f x - a)^2) := by
  simp only [osc]
  rw [Real.sq_sqrt (mean_nonneg _ (fun _ => sq_nonneg _)), mean_sq_sub hf,
    mean_sq_sub hf a]
  nlinarith [sq_nonneg (mean B f - a)]

theorem osc_one_le_two (hf : MemLp f 2 (volume.restrict B.region)) :
    osc .one B f ≤ osc .two B f := by
  have ha : MemLp (fun x => |f x - mean B f|) 2 (volume.restrict B.region) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (hf.sub (memLp_const (mean B f))).norm
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs, osc] using mean_sq_le ha

theorem seminorm_unit_iff : seminorm s p Q f ≤ 1 ↔
    ∀ B, tests s Q B → osc p B f ≤ 1 := by
  simp only [seminorm, iSup_le_iff, ENNReal.ofReal_le_one]

theorem seminorm_one_le_two (hf : space s .two Q f) :
    seminorm s .one Q f ≤ seminorm s .two Q f := by
  exact iSup_mono fun B => iSup_mono fun hB =>
    ENNReal.ofReal_le_ofReal (osc_one_le_two (hf.at_ball hB))

end EuclideanBallJN
