module
public import Gap.Core.Replacement.Flux

/-! # The full Fisher coefficient cancels in the differentiated truncated pairing -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

theorem cancellation {B a P V G S Z W : ℝ} (ht : 0 < t) (hP : 0 < P) (ha : 0 ≤ a)
    (haB : a ≤ B) (hG : 0 ≤ G) (hS : 0 ≤ S) (hZ : Z ≤ W) (h : S/P-P/(2*t)-G ≤ V) :
    let r := scale (3/4) t P;
    -(3*B*G) - weight t P*W +
      (flux r B a*V + (weight t P*Z - 2*a*t^(3/4:ℝ)/(1+r)^3*S + 3*B*response r*(S/P))) ≤
      dTest B a t P V := by
  let r := scale (3/4) t P
  have hr : 0 < r := pos_scale _ ht hP
  have hc := resp_mem hr.le
  have hb := ha.trans haB
  have hw : 0 ≤ weight t P := div_nonneg zero_le_one (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hb) hc.1)
  rw [div_mul_eq_div_div] at h1
  have h2 : 3*B*response r*G ≤ 3*B*G :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hc.2) hG
  have h3 : 0 ≤ (B-a)*response r*P/t :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr haB) hc.1) hP.le) ht.le
  have h4 : 0 ≤ 2*a*t^(3/4:ℝ)/(1+r)^3*S := by positivity
  have h5 := mul_le_mul_of_nonneg_left hZ hw
  dsimp only [dTest]
  unfold r at *
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 ⊢
  linarith only [h1,h2,h3,h4,h5]

def lossGradient (p : ℝ → Amb n → ℝ) (φ : Amb n → ℝ) (t : ℝ) (z : Amb n) :=
  weight t (p t z) * (‖gradS (p t) z‖ * ‖gradS φ z‖)

theorem Bounds.loss_continuous (h : Bounds p K) (hφ : ContDiff ℝ ∞ φ) (ht : 0 < t) :
    ContinuousOn (lossGradient p φ t) (shell n) := by
  have hd : ContinuousOn (fun z => (1+scale (3/4) t (p t z))^2) (shell n) :=
    (continuousOn_const.add ((h.scaled (3/4)).spatial ht)).pow 2
  exact (continuousOn_const.div hd (fun z hz =>
    (sq_pos_of_pos (add_pos zero_lt_one (pos_scale _ ht (h.positive _ ht z hz)))).ne')).mul
    (((contDiff_gradS (h.smooth t ht)).continuous.norm.mul
      (contDiff_gradS hφ).continuous.norm).continuousOn)

theorem Bounds.test_rate_lower (hn : 0 < n) (h : Bounds p K) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ z ∈ shell n, φ z ∈ Icc 0 B) (ht : 0 < t) (ht1 : t ≤ 1) :
    -(3*B*(K/Real.sqrt t)) - (∫ z, lossGradient p φ t z ∂round n) ≤
      ∫ z, testRate p B φ t z ∂round n := by
  obtain ⟨G,hG,hG0,hGi,hV⟩ := (h.budget t ht ht1).2
  obtain ⟨g,hg,hp,he⟩ := positive_extension (h.smooth t ht) (h.positive t ht)
  have hl := shell_integrable (h.loss_continuous hφ ht)
  have hG' : Integrable (fun z => -(3*B*G z)) (round n) := (hG.const_mul _).neg
  have hi : -(3*B*(K/Real.sqrt t)) - (∫ z, lossGradient p φ t z ∂round n) ≤
      ∫ z, -(3*B*G z) - lossGradient p φ t z ∂round n := by
    rw [integral_sub hG' hl,integral_neg,integral_const_mul]
    exact sub_le_sub (neg_le_neg (mul_le_mul_of_nonneg_left hGi (by positivity))) le_rfl
  apply hi.trans
  refine green_comparison hn (h.smooth t ht) (flux_smooth hg hp ht hφ B)
    (hG'.sub hl) ((h.testRate_joint B hφ.continuous).integrable ht) ?_
  filter_upwards [round_support n,hG0,hV] with z hz h0 hv
  have hg' := (grad_local (he z hz)).eq_of_nhds
  rw [← hg',flux_pair hg hp ht hφ B z,hg']
  unfold fluxTest
  rw [(he z hz).eq_of_nhds]
  exact cancellation ht (h.positive _ ht _ hz) (hφB z hz).1 (hφB z hz).2 h0
    (sq_nonneg _) (real_inner_le_norm (gradS (p t) z) (gradS φ z)) hv

end YauGap.Replacement
