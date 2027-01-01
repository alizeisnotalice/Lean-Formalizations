module
public import Gap.Core.Entropy.Norm

/-! # Approximation and signed smooth inputs -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

open scoped ENNReal
open YauGap.Recovery

theorem eps_limit {a b : ℝ≥0∞} (C : ℝ) (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal (C*ε)) :
    a ≤ b := by
  have ht : Tendsto (fun ε : ℝ => b + ENNReal.ofReal (C*ε)) (𝓝[>] 0)
      (𝓝 (b + ENNReal.ofReal (C*0))) :=
    tendsto_const_nhds.add ((ENNReal.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).continuousWithinAt)
  simpa using ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

theorem one_le_exponent {p : ℝ} (hp : 1 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp

theorem exponent_gt {p : ℝ} (hp : 1 < p) (t : ℝ) : 1 < heatExponent p t :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp) (Real.exp_pos _))

theorem integral_error {g : Amb n → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : Integrable g (round n)) (he : eLpNorm g p (round n) ≤ ENNReal.ofReal ε) :
    (∫ x, ‖g x‖ ∂round n) ≤ ε := by
  have h := (eLpNorm_le_eLpNorm_of_exponent_le hp).trans he
  rw [MemLp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hg)] at h
  simpa only [ENNReal.toReal_one,Real.rpow_one,inv_one,ENNReal.ofReal_le_ofReal_iff hε] using h

theorem signed_hyper (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    {p : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    eLpNorm (U f t) (ENNReal.ofReal (heatExponent p t)) (round n) ≤
      eLpNorm f (ENNReal.ofReal p) (round n) := by
  apply eps_limit 1
  intro ε hε
  rw [one_mul]
  let g := fun z => Real.sqrt (f z^2 + ε^2)
  have hpos (z : Amb n) : 0 < f z^2 + ε^2 := by positivity
  have hg : ContDiff ℝ ∞ g := ((hf.pow 2).add contDiff_const).sqrt (fun z => (hpos z).ne')
  have hg' (z : Amb n) : 0 < g z := Real.sqrt_pos.mpr (hpos z)
  have hl (z : Amb n) : |f z| ≤ g z := by
    unfold g
    rw [Real.le_sqrt (abs_nonneg _) (hpos z).le,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hu (z : Amb n) : ‖g z‖ ≤ ‖f z‖+ε := by
    rw [Real.norm_eq_abs,abs_of_pos (hg' z),Real.norm_eq_abs]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_abs (f z),mul_nonneg (abs_nonneg (f z)) hε.le]⟩
  have hU (z : Amb n) (hz : z ∈ shell n) : ‖U f t z‖ ≤ U g t z := by
    rw [Real.norm_eq_abs,abs_le]
    have hi := round_heat_apply_mono hn ht hf.continuous.neg hg.continuous
      (fun y _ => (neg_le_abs (f y)).trans (hl y)) hz
    have he : U (-f) t z = -U f t z := by
      by_cases h0 : t = 0
      · subst t; simp
      simp only [U,heatApply,ite_eq_right h0,Pi.neg_apply,mul_neg,integral_neg]
    change U (-f) t z ≤ U g t z at hi
    rw [he] at hi
    exact ⟨neg_le.mp hi,round_heat_apply_mono hn ht hf.continuous hg.continuous
      (fun y _ => (le_abs_self _).trans (hl y)) hz⟩
  apply le_trans (eLpNorm_mono_ae_real (U_smooth hn hf ht).continuous.aestronglyMeasurable
    ((round_support n).mono fun z hz => hU z hz))
  apply le_trans (positive_hyper hn hg (fun z _ => hg' z) hp ht)
  have he := eps_bound (g := fun z => ‖f z‖) hg.continuous (one_le_exponent hp.le) hε.le
    (fun z _ => hu z)
  rwa [eLpNorm_norm _ hf.continuous.aestronglyMeasurable] at he

end YauGap.Entropy
