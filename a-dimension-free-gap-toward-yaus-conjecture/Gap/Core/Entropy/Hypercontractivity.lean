module
public import Gap.Core.Entropy.Approximation

/-! # The exact hypercontractive exponent for all Lᵖ data -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

open scoped ENNReal
open YauGap.Recovery

theorem kernel_mul_integrable (hn : 0 < n) (ht : 0 < t) (x : Amb n)
    (hf : Integrable f (round n)) : Integrable (fun z => kernel n t x z * f z) (round n) := by
  have h := integrable_smul_of_continuousOn_compact_support (compact_shell n) (round_support n)
    (kernel_slice hn ht x).continuous.continuousOn hf
  simpa only [smul_eq_mul,mul_comm] using h

theorem approximation_bound (hn : 0 < n) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Amb n → ℝ, Integrable f (round n) → Integrable g (round n) →
      ∀ x ∈ shell n, ‖U f t x - U g t x‖ ≤ C*(∫ z, ‖(f-g) z‖ ∂round n) := by
  obtain ⟨B,hB⟩ := ((compact_shell n).prod (compact_shell n)).exists_bound_of_continuousOn
    (kernel_smooth hn ht).continuous.continuousOn
  let C := max B 0
  refine ⟨C,le_max_right _ _,?_⟩
  intro f g hf hg z hz
  rw [U,U,heatApply,heatApply,ite_eq_right ht.ne',ite_eq_right ht.ne',
    ← integral_sub (kernel_mul_integrable hn ht z hf) (kernel_mul_integrable hn ht z hg),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.sub hg).norm.const_mul C)
  filter_upwards [round_support n] with y hy
  rw [← mul_sub,norm_mul,Pi.sub_apply]
  exact mul_le_mul_of_nonneg_right ((hB (z,y) ⟨hz,hy⟩).trans (le_max_left _ _)) (norm_nonneg _)

theorem hypercontractive (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (round n)) (ht : 0 ≤ t) :
    eLpNorm (U f t) (ENNReal.ofReal (heatExponent p t)) (round n) ≤
      eLpNorm f (ENNReal.ofReal p) (round n) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [heatExponent]
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal (heatExponent p t)
  have hp' : 1 ≤ P := one_le_exponent hp.le
  have hq' : 1 ≤ Q := one_le_exponent (exponent_gt hp t).le
  have hi := hf.integrable hp'
  have hu := (U_integrable_smooth hn hi ht).continuous
  obtain ⟨C,hC,h⟩ := approximation_bound hn ht
  apply eps_limit (1+C)
  intro ε hε
  obtain ⟨g,_,hg,he⟩ := hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp' hε
  have hgi := round_int hn hg.continuous
  have hg' : eLpNorm g P (round n) ≤ eLpNorm f P (round n) + ENNReal.ofReal ε := by
    have hle := eLpNorm_sub_le (f := f) (g := f-g) (μ := round n) hp'
    rw [sub_sub_cancel] at hle
    exact hle.trans (add_le_add le_rfl he)
  have hdiff : eLpNorm (U f t - U g t) Q (round n) ≤ ENNReal.ofReal (C*ε) := by
    have hc := (hu.sub (U_smooth hn hg ht.le).continuous).aestronglyMeasurable (μ := round n)
    have h1 := integral_error hp' hε.le (show Integrable (f-g) (round n) from hi.sub hgi) he
    have h2 : ∀ᵐ x ∂round n, ‖(U f t - U g t) x‖ ≤ C*ε :=
      (round_support n).mono fun x hx => (h f g hi hgi x hx).trans
        (mul_le_mul_of_nonneg_left h1 hC)
    simpa using (eLpNorm_le_of_ae_bound (p := Q) hc h2)
  have hle := eLpNorm_add_le (f := U g t) (g := U f t - U g t) (μ := round n) hq'
  rw [add_sub_cancel] at hle
  refine hle.trans ((add_le_add ((signed_hyper hn hg hp ht.le).trans hg') hdiff).trans ?_)
  rw [add_assoc,← ENNReal.ofReal_add hε.le (mul_nonneg hC hε.le),add_mul,one_mul]

end YauGap.Entropy
