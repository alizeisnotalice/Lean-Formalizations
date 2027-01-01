module
public import Gap.Core.Replacement.Comparison

/-! # A common shift and its reflection give signed bounds with one global mass -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

variable {s B : ℝ}

theorem abs_le_sup (hφ : Continuous φ) (hx : x ∈ shell n) : |φ x| ≤ roundSupNorm φ :=
  le_csSup ((compact_shell n).image hφ.abs).bddAbove ⟨x,hx,rfl⟩

theorem sup_nonneg (hφ : Continuous φ) : 0 ≤ roundSupNorm φ := by
  obtain ⟨x,hx⟩ := (round_support n).exists
  exact (abs_nonneg _).trans (abs_le_sup hφ hx)

theorem dir_shift (hφ : ContDiff ℝ ∞ φ) (M : ℝ) :
    dir (fun z => M+φ z) = dir φ ∧ dir (fun z => M-φ z) = dir φ := by
  constructor
  · unfold dir
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards with z
    have he := grad_comp (φ := fun r => M+r) hφ z ((hasDerivAt_id' (φ z)).const_add M)
    simp only [he,one_smul]
  · unfold dir
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards with z
    have he := grad_comp (φ := fun r => M-r) hφ z ((hasDerivAt_id' (φ z)).const_sub M)
    simp only [he,neg_smul,one_smul,norm_neg]

theorem Bounds.shift_pair (h : Bounds p K) (hφ : Continuous φ) (M : ℝ) (ht : 0 < t) :
    pair p (fun z => M + φ z) t = M*(∫ z, p 1 z ∂round n) + pair p φ t ∧
    pair p (fun z => M - φ z) t = M*(∫ z, p 1 z ∂round n) - pair p φ t := by
  have hi := h.pair_integrable hφ ht
  have hj := (h.joint.integrable ht).const_mul M
  unfold pair
  constructor
  · simp only [add_mul,integral_add hj hi,integral_const_mul,h.mass t ht]
  · simp only [sub_mul,integral_sub hj hi,integral_const_mul,h.mass t ht]

def price (K : ℝ) := 2 * prefactor K + 8 * Real.sqrt K

theorem prefactor_nonneg (hK : 0 ≤ K) : 0 ≤ prefactor K := by
  unfold prefactor tailBudget logBudget
  positivity

theorem price_nonneg (hK : 0 ≤ K) : 0 ≤ price K :=
  add_nonneg (mul_nonneg zero_le_two (prefactor_nonneg hK)) (by positivity)

theorem Bounds.signed (hn : 0 < n) (h : Bounds p K) (hφ : ContDiff ℝ ∞ φ)
    (hs : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    |pair p φ s - pair p φ t| ≤ price K * (roundSupNorm φ/(1+|Real.log t|) +
      t^(1/8:ℝ) * dir φ) := by
  let M := roundSupNorm φ
  have hM : 0 ≤ M := sup_nonneg hφ.continuous
  have hB : 0 ≤ 2*M := by positivity
  have hv (z) (hz : z ∈ shell n) : -M ≤ φ z ∧ φ z ≤ M :=
    abs_le.mp (abs_le_sup hφ.continuous hz)
  have hu := h.one_sided hn hB (contDiff_const (c := M) |>.add hφ)
    (fun z hz => ⟨by linarith [(hv z hz).1],by linarith [(hv z hz).2]⟩) hs hst ht1
  have hl := h.one_sided hn hB (contDiff_const (c := M) |>.sub hφ)
    (fun z hz => ⟨by linarith [(hv z hz).2],by linarith [(hv z hz).1]⟩) hs hst ht1
  have ht := hs.trans_le hst
  rw [(dir_shift hφ M).1, (h.shift_pair hφ.continuous M hs).1,
    (h.shift_pair hφ.continuous M ht).1] at hu
  rw [(dir_shift hφ M).2, (h.shift_pair hφ.continuous M hs).2,
    (h.shift_pair hφ.continuous M ht).2] at hl
  have hp := prefactor_nonneg h.nonneg
  have hd : 0 ≤ dir φ := Real.sqrt_nonneg _
  have ha : 0 ≤ 8 * Real.sqrt K * (M/(1+|Real.log t|)) := by positivity
  have hb : 0 ≤ 2 * prefactor K * (t^(1/8:ℝ)*dir φ) := by positivity
  change _ ≤ price K * (M/_ + _)
  unfold price
  simp only [div_eq_mul_inv] at hu hl ha hb ⊢
  exact abs_le.mpr ⟨by linarith only [ha,hb,hl], by linarith only [ha,hb,hu]⟩

end YauGap.Replacement
