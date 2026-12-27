module

public import Mathlib
public import R356PVCut

/-! Kernel regularity, local averages and an estimate for the tail at a Lebesgue point. -/

@[expose] public section
noncomputable section
namespace R356.Actual.PV
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff InnerProductSpace
set_option maxHeartbeats 2600000

variable {d k : ℕ} {P : Space d → ℝ} {f : Space d → ℂ}

/-- Degree minus d after normalizing both arguments with the same length. -/
lemma rescale (hP : SphereHom k P) {s : ℝ} (hs : 0 < s) (z : Space d) :
    kernelScalar k P (s⁻¹ • z) = (s ^ d) • kernelScalar k P z := by
  by_cases h : z = 0
  · subst z
    by_cases hd : d = 0
    · simp only [smul_zero, show s ^ d = 1 by rw [hd, pow_zero], one_smul]
    · simp [kernelScalar, zero_pow (show d + k ≠ 0 by omega)]
  have hn := norm_pos_iff.mpr h
  unfold kernelScalar
  rw [hP.scale _ (inv_pos.mpr hs), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [mul_pow, inv_pow, inv_pow, pow_add s]
  field_simp
  <;> ring

/-- A uniform first derivative bound on an annulus, rescaled to every nonzero center. -/
lemma regularity (hP : SphereHom k P) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b : Space d, 0 < ‖a‖ → ‖b - a‖ ≤ ‖a‖ / 2 →
      ‖kernelScalar k P b - kernelScalar k P a‖ ≤ L * ‖b - a‖ / ‖a‖ ^ (d + 1) := by
  let S : Set (Space d) := {z | (1 : ℝ) / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  have hS : IsCompact S := by
    have hclosed : IsClosed S :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    apply (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset hclosed
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.2
  have hs (z) (hz : z ∈ S) : ContDiffAt ℝ 1 (kernelScalar k P) z := by
    have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz.1
    have h1 : ContDiffAt ℝ 1 P z := (hP.smooth.of_le (by simp)).contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun u : Space d => ‖u‖ ^ (d + k)) z :=
      (contDiffAt_norm ℝ (norm_pos_iff.mp hzn)).pow _
    have hnum : ContDiffAt ℝ 1 (fun u => R356.kernelConst d k * P u) z :=
      contDiffAt_const.mul h1
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (hnum.div h2 (pow_ne_zero _ hzn.ne'))
  have hc : ContinuousOn (fderiv ℝ (kernelScalar k P)) S :=
    fun z hz => ((hs z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  let L := max C 1
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a b ha hb
  let u := ‖a‖⁻¹ • a
  let v := ‖a‖⁻¹ • b
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      inv_mul_cancel₀ ha.ne']
  have hv : ‖v - u‖ = ‖a‖⁻¹ * ‖b - a‖ := by
    unfold u v
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have hv' : v ∈ closedBall u (1 / 2) := by
    rw [mem_closedBall, dist_eq_norm, hv, inv_mul_le_iff₀ ha]
    linarith
  have hsub : closedBall u (1 / 2) ⊆ S := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h := abs_le.mp ((abs_norm_sub_norm_le z u).trans hz)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmv : ‖kernelScalar k P v - kernelScalar k P u‖ ≤ L * ‖v - u‖ :=
    (convex_closedBall u (1 / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hs z (hsub hz)).differentiableAt (by norm_num))
      (fun z hz => (hC z (hsub hz)).trans (le_max_left _ _))
      (mem_closedBall_self (by norm_num)) hv'
  rw [hv] at hmv
  unfold u v at hmv
  rw [rescale hP ha, rescale hP ha, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos ha d)] at hmv
  rw [pow_succ]
  calc
    _ ≤ L * (‖a‖⁻¹ * ‖b - a‖) / ‖a‖ ^ d :=
      (le_div_iff₀ (pow_pos ha _)).mpr (by rw [mul_comm]; exact hmv)
    _ = _ := by field_simp <;> ring

/-- Volume of the closed unit ball. -/
def V (d : ℕ) := (volume : Measure (Space d)).real (closedBall 0 1)

lemma V_pos (d : ℕ) : 0 < V d :=
  ENNReal.toReal_pos (measure_closedBall_pos volume (0 : Space d) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

lemma vol_eq (x : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r) = r ^ d * V d := by
  rw [Measure.addHaar_real_closedBall' _ _ hr.le]
  simp [V, Space, R493.DVec, finrank_euclideanSpace]

/-- A local estimate valid for every sufficiently small positive real radius. -/
def LocalBound (g : Space d → ℝ) (x : Space d) : Prop :=
  ∀ A : ℝ, g x < A → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    (∫ z in closedBall x r, g z) ≤ r ^ d * V d * A

lemma ae_local {g : Space d → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume, LocalBound g x := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg 0] with x hx
  intro A hA
  have ht := hx (fun _ : ℝ => x) id (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)))
    (.of_forall (fun _ => mem_closedBall_self (by simp)))
  filter_upwards [ht.eventually (gt_mem_nhds hA), self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  change (⨍ z in closedBall x r, g z) < A at h
  rw [setAverage_eq, smul_eq_mul, vol_eq x hr] at h
  exact ((inv_mul_lt_iff₀ (mul_pos (pow_pos hr _) (V_pos _))).mp h).le

/-- Weighted mass of the input beyond radius r. -/
def tail (f : Space d → ℂ) (x : Space d) (r : ℝ) : ℝ :=
  ∫ z, tailWeight (d + 1) x r z * ‖f z‖

lemma tail_int (hd : 0 < d) (hf : MemLp f 2 volume) (x : Space d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => tailWeight (d + 1) x r z * ‖f z‖) :=
  (weight_mem hd (Nat.le_succ d) x hr).integrable_mul hf.norm

lemma tail_anti (hd : 0 < d) (hf : MemLp f 2 volume) (x : Space d) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) : tail f x s ≤ tail f x r := by
  apply integral_mono (tail_int hd hf x (hr.trans_le hrs)) (tail_int hd hf x hr)
  intro z
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hz : s < ‖x - z‖
  · simp [tailWeight, hz, hrs.trans_lt hz]
  · simpa [tailWeight, hz] using weight_nonneg (d + 1) x z r

lemma tail_step (hd : 0 < d) (hf : MemLp f 2 volume) (x : Space d) {r q : ℝ}
    (hr : 0 < r) (h : (∫ z in closedBall x (2 * r), ‖f z‖) ≤ (2 * r) ^ d * V d * q) :
    tail f x r ≤ tail f x (2 * r) + 2 ^ d * V d * q / r := by
  let A := closedBall x (2 * r)
  let g := A.indicator (fun z => ‖f z‖)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hf.norm.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _))
  calc
    _ ≤ ∫ z, tailWeight (d + 1) x (2 * r) z * ‖f z‖ + (r ^ (d + 1))⁻¹ * g z := by
      apply integral_mono (tail_int hd hf x hr) ((tail_int hd hf x (by positivity : 0 < 2 * r)).add
        (hg.const_mul _))
      intro z
      change tailWeight (d + 1) x r z * ‖f z‖ ≤
        tailWeight (d + 1) x (2*r) z * ‖f z‖ + (r ^ (d + 1))⁻¹ * g z
      by_cases hz : 2 * r < ‖x - z‖
      · have hz' : z ∉ A := by
          unfold A
          rw [mem_closedBall, dist_comm, dist_eq_norm]
          exact not_le.mpr hz
        have hz'' : r < ‖x - z‖ := by linarith
        simp [tailWeight, hz, hz'', g, hz']
      · have hz' : z ∈ A := by
          rw [show A = closedBall x (2 * r) from rfl, mem_closedBall, dist_comm, dist_eq_norm]
          exact le_of_not_gt hz
        rw [show g z = ‖f z‖ from indicator_of_mem hz' _]
        apply le_add_of_nonneg_of_le (mul_nonneg (weight_nonneg ..) (norm_nonneg _))
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        by_cases hz'' : r < ‖x - z‖
        · simp only [tailWeight, indicator_of_mem (show ‖x - z‖ ∈ Ioi r from hz'')]
          exact inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hz''.le _)
        · rw [tailWeight, indicator_of_notMem (show ‖x - z‖ ∉ Ioi r from hz'')]
          exact inv_nonneg.mpr (pow_nonneg hr.le _)
    _ ≤ _ := by
      rw [integral_add (tail_int hd hf x (by positivity : 0 < 2 * r)) (hg.const_mul _), integral_const_mul,
        show (∫ z, g z) = ∫ z in closedBall x (2 * r), ‖f z‖ from integral_indicator measurableSet_closedBall]
      apply add_le_add le_rfl
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (r ^ (d + 1))⁻¹)).trans ?_
      rw [mul_pow, pow_succ]
      field_simp
      <;> exact le_of_eq (by ring)

/-- Iterate the annular estimate up to a fixed large radius, with no infinite sum. -/
lemma tail_eventually (hd : 0 < d) (hf : MemLp f 2 volume) (x : Space d) {q : ℝ}
    (hL : LocalBound (fun z => ‖f z‖) x) (hq : ‖f x‖ < q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r * tail f x r ≤ (1 + 2 * (2 ^ d * V d)) * q := by
  obtain ⟨s, hs, hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hL q hq)
  change 0 < s at hs
  let R := s / 2
  have hR : 0 < R := by unfold R; positivity
  let A := 2 ^ d * V d * q
  have hq' := (norm_nonneg _).trans_lt hq
  have hA : 0 < A := by have := V_pos d; unfold A; positivity
  have hrec (n : ℕ) (r : ℝ) (hr : 0 < r) (hn : R ≤ 2 ^ n * r) :
      tail f x r ≤ tail f x R + 2 * A / r := by
    induction n generalizing r with
    | zero =>
      simp only [pow_zero, one_mul] at hn
      exact le_add_of_le_of_nonneg (tail_anti hd hf x hR hn) (by positivity)
    | succ n ih =>
      by_cases h : R ≤ r
      · exact le_add_of_le_of_nonneg (tail_anti hd hf x hR h) (by positivity)
      · have hstep := tail_step hd hf x hr (q := q)
          (hs' (show 2 * r ∈ Ioo 0 s from ⟨by positivity, by unfold R at h; linarith⟩))
        have hih := ih (2 * r) (by positivity) (by rw [← mul_assoc, ← pow_succ]; exact hn)
        refine hstep.trans ((add_le_add hih le_rfl).trans ?_)
        change tail f x R + 2 * A / (2 * r) + A / r ≤ _
        exact le_of_eq (by field_simp <;> ring)
  have ht : Tendsto (fun r => r * tail f x R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht0.mul_const (tail f x R)
  filter_upwards [ht.eventually (gt_mem_nhds hq'), self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  change r * tail f x R < q at h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / r) (by norm_num : (1 : ℝ) < 2)
  have hr' := hrec n r hr ((div_lt_iff₀ hr).mp hn).le
  calc
    _ ≤ r * (tail f x R + 2 * A / r) := mul_le_mul_of_nonneg_left hr' hr.le
    _ = r * tail f x R + 2 * A := by field_simp <;> ring
    _ ≤ _ := by unfold A; linarith

end R356.Actual.PV
end
