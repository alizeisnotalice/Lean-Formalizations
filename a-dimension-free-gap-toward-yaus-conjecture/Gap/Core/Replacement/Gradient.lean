module
public import Gap.Core.Replacement.Cancellation
public import Gap.Angular.AngularIntegrals

/-! # The remaining weighted gradient cost has integrable time singularity -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

def dir (φ : Amb n → ℝ) := Real.sqrt (∫ z, ‖gradS φ z‖^2 ∂round n)

theorem weight_sq_le {P a : ℝ} (ht : 0 < t) (hP : 0 < P) :
    (weight t P * a)^2 ≤ (a^2/P)/t^(3/4:ℝ) := by
  have hr := pos_scale (3/4) ht hP
  have hz : t^(3/4:ℝ)*P ≤ (1+scale (3/4) t P)^4 :=
    (le_add_of_nonneg_left zero_le_one : scale (3/4) t P ≤ 1+scale (3/4) t P).trans
      (le_self_pow₀ (le_add_of_nonneg_right hr.le) (by decide))
  rw [mul_pow, weight,div_pow,one_pow,← pow_mul]
  norm_num
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg a)]

theorem sqrt_rate (ht : 0 < t) (hK : 0 ≤ K) :
    Real.sqrt ((K/t)/t^(3/4:ℝ)) = Real.sqrt K*t^(-(7/8):ℝ) := by
  rw [Real.sqrt_div (by positivity),Real.sqrt_div hK,← div_mul_eq_div_div,
    Real.sqrt_eq_rpow t,Real.sqrt_eq_rpow (t^(3/4:ℝ)),← Real.rpow_mul ht.le,
    ← Real.rpow_add ht,Real.rpow_neg ht.le,div_eq_mul_inv]
  ring_nf

theorem Bounds.gradient_loss (h : Bounds p K) (hφ : ContDiff ℝ ∞ φ) (ht : 0 < t)
    (ht1 : t ≤ 1) : (∫ z, lossGradient p φ t z ∂round n) ≤
      Real.sqrt K*dir φ*t^(-(7/8):ℝ) := by
  let f := fun z => weight t (p t z) * ‖gradS (p t) z‖
  have hd : ContinuousOn (fun z => (1+scale (3/4) t (p t z))^2) (shell n) :=
    (continuousOn_const.add ((h.scaled (3/4)).spatial ht)).pow 2
  have hc : ContinuousOn f (shell n) :=
    (continuousOn_const.div hd (fun z hz =>
      (sq_pos_of_pos (add_pos zero_lt_one (pos_scale _ ht (h.positive _ ht z hz)))).ne')).mul
      (contDiff_gradS (h.smooth t ht)).continuous.norm.continuousOn
  obtain ⟨C,hC⟩ := (compact_shell n).exists_bound_of_continuousOn hc
  have hf : MemLp f 2 (round n) := MemLp.of_bound (shell_integrable hc).aestronglyMeasurable C
    ((round_support n).mono fun z hz => hC z hz)
  have hg := shell_memLp (contDiff_gradS hφ).continuous.norm 2
  have hi : Integrable (fun z => ‖gradS (p t) z‖^2 / p t z) (round n) :=
    shell_integrable (((contDiff_gradS (h.smooth t ht)).continuous.norm.pow 2).continuousOn.div
      (h.joint.spatial ht) (fun z hz => (h.positive _ ht _ hz).ne'))
  have hk : (∫ z, f z ^ 2 ∂round n) ≤ (K/t)/t^(3/4:ℝ) := by
    apply (integral_mono_ae (shell_integrable (hc.pow 2)) (hi.div_const (t^(3/4:ℝ)))
      ((round_support n).mono fun z hz => weight_sq_le ht (h.positive _ ht _ hz))).trans
    rw [integral_div]
    exact div_le_div_of_nonneg_right (h.budget t ht ht1).1 (by positivity)
  calc
    _ = ∫ z, |f z| * |‖gradS φ z‖| ∂round n := by
      apply integral_congr_ae
      filter_upwards with z
      have hw : 0 ≤ weight t (p t z) := div_nonneg zero_le_one (sq_nonneg _)
      dsimp only [f,lossGradient]
      rw [abs_of_nonneg (mul_nonneg hw (norm_nonneg _)),abs_of_nonneg (norm_nonneg _),mul_assoc]
    _ ≤ _ := integral_abs_mul_le_sqrt_mul_sqrt hf hg
    _ ≤ Real.sqrt ((K/t)/t^(3/4:ℝ)) * dir φ :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _)
    _ = _ := by rw [sqrt_rate ht h.nonneg]; ring

end YauGap.Replacement
