module
public import Gap.Core.Entropy.Varying
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Positive smooth data and general signed kernel bounds -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

open scoped ENNReal
open YauGap.Recovery

theorem shell_memLp (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p (round n) := by
  obtain ⟨C,hC⟩ := (compact_shell n).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((round_support n).mono fun x hx => hC x hx)

theorem U_integrable_smooth (hn : 0 < n) (hf : Integrable f (round n)) (ht : 0 < t) :
    ContDiff ℝ ∞ (U f t) := by
  let g := hf.1.mk f
  have he : f =ᵐ[round n] g := hf.1.ae_eq_mk
  have hg := hf.congr he
  have hc : ContDiff ℝ ∞ (Function.uncurry (kernel n t)) := kernel_smooth hn ht
  rw [U,heatApply_congr_ae_of_ne_zero _ ht.ne' he]
  have hU := contDiffOn_weighted_integral_compact_support (round n) (compact_shell n)
    (round_support n) isOpen_univ hc.contDiffOn hg hf.1.measurable_mk
  rw [contDiffOn_univ] at hU
  simpa only [show heatApply (kernel n) t g = fun z =>
      ∫ y, kernel n t z y * g y ∂round n from funext fun _ => ite_eq_right ht.ne'] using hU

theorem norm_moment (hf : Continuous f) (hp : ∀ z ∈ shell n, 0 < f z) {p : ℝ} (hp₀ : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) (round n) = ENNReal.ofReal (moment f p ^ p⁻¹) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
    (shell_memLp hf _),ENNReal.toReal_ofReal hp₀.le]
  unfold moment
  have h : (∫ z, ‖f z‖ ^ p ∂round n) = ∫ z, f z ^ p ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (hp z hz)]
  rw [h]

theorem positive_hyper (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z ∈ shell n, 0 < f z) {p : ℝ} (hp₀ : 1 < p) (ht : 0 ≤ t) :
    eLpNorm (U f t) (ENNReal.ofReal (heatExponent p t)) (round n) ≤
      eLpNorm f (ENNReal.ofReal p) (round n) := by
  rw [norm_moment (U_smooth hn hf ht).continuous (fun _ hz => U_pos hn hf.continuous hp ht hz)
    (heatExponent_pos hp₀ t),norm_moment hf.continuous hp (zero_lt_one.trans hp₀)]
  exact ENNReal.ofReal_le_ofReal (smooth_hyper_moment hn hf hp hp₀ ht)

theorem eps_bound {g : Amb n → ℝ} (hf : Continuous f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z ∈ shell n, ‖f z‖ ≤ g z + ε) :
    eLpNorm f p (round n) ≤ eLpNorm g p (round n) + ENNReal.ofReal ε := by
  have he : eLpNorm (fun _ : Amb n => ε) p (round n) = ENNReal.ofReal ε := by
    rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero (round n))]
    simp [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hε]
  rw [← he]
  exact (eLpNorm_mono_ae_real hf.aestronglyMeasurable
    (g := g + fun _ => ε) ((round_support n).mono fun z hz => h z hz)).trans (eLpNorm_add_le hp)

end YauGap.Entropy
