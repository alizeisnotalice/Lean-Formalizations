module

public import Gap.Paper.FixedRankDavies
public import Gap.Angular.TensorBochner

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2200000

def fixedRankRoundL2 (V : Amb n → FixedRank n k) : ℝ :=
  Real.sqrt (∫ x,‖V x‖^2 ∂round n)

def fixedRankRoundH1 (t : ℝ) (V : Amb n → FixedRank n k) : ℝ :=
  Real.sqrt ((∫ x, ‖fixedRankJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖V x‖^2 ∂round n))

def exponentialFixedRank (φ : Amb n → ℝ) (V : Amb n → FixedRank n k) : Amb n → FixedRank n k :=
  fun x => Real.exp (φ x) • V x

theorem exponentialFixedRank_smooth {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (exponentialFixedRank φ V) :=
  (Real.contDiff_exp.comp hφ).smul hV

theorem fixedRankRoundL2_nonneg (V : Amb n → FixedRank n k) : 0 ≤ fixedRankRoundL2 V := Real.sqrt_nonneg _

theorem fixedRankRoundH1_nonneg (t : ℝ) (V : Amb n → FixedRank n k) : 0 ≤ fixedRankRoundH1 t V := Real.sqrt_nonneg _

private theorem norm_add_sq_le (E : Type*) [NormedAddCommGroup E] (u v : E) :
    ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

theorem exponentialFixedRank_jet_sq_le (hn : 0 < n)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hB : ‖gradS φ x‖ ≤ Λ) :
    ‖fixedRankJet (exponentialFixedRank φ V) x‖^2 ≤
      2*‖Real.exp (φ x) • fixedRankJet V x‖^2 +
      2*Λ^2*‖exponentialFixedRank φ V x‖^2 := by
  have he : fixedRankJet (exponentialFixedRank φ V) x =
      (Real.exp (φ x) • fixedRankJet V x) +
        (Real.exp (φ x) • fixedRankWeightJet φ (V x) x) :=
    (fixedRankJet_exp_mul hφ hV x).trans (smul_add _ _ _)
  have hJ : ‖Real.exp (φ x) • fixedRankWeightJet φ (V x) x‖ ≤
      Λ*‖exponentialFixedRank φ V x‖ := by
    rw [exponentialFixedRank,norm_smul,norm_smul,fixedRankWeightJet_norm hn φ (V x) hx]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (norm_nonneg (V x))) (norm_nonneg (Real.exp (φ x)))
    exact hh.trans_eq (by ring)
  have h := pow_le_pow_left₀ (norm_nonneg _) hJ 2
  rw [mul_pow] at h
  change _ ≤ Λ^2*‖exponentialFixedRank φ V x‖^2 at h
  rw [he]
  exact (norm_add_sq_le _ _ _).trans (by linarith only [h])

theorem fixedRankRoundH1_weighted_heat (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    fixedRankRoundH1 t (exponentialFixedRank φ (fixedRankRotationHeat hn (Real.toNNReal l) V)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2) * Real.exp (2*Λ^2*l) * fixedRankRoundL2 (exponentialFixedRank φ V) := by
  let W := fixedRankRotationHeat hn (Real.toNNReal l) V
  let G := ∫ x,‖Real.exp (φ x) • fixedRankJet W x‖^2 ∂round n
  let M := ∫ x,‖exponentialFixedRank φ W x‖^2 ∂round n
  let Q := ∫ x,‖exponentialFixedRank φ V x‖^2 ∂round n
  have hW := fixedRankRotationHeat_contDiff hn (Real.toNNReal l) hV
  have hG₀ : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hM₀ : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hQ₀ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hD : M+l*G ≤ Real.exp (4*Λ^2*l)*Q := by
    simpa only [M,G,Q,W,exponentialFixedRank] using fixedRankHeat_weighted_davies hn hV hφ hΛ hl.le hφG
  have hG : G ≤ Real.exp (4*Λ^2*l)*Q/l := (le_div_iff₀ hl).2 (by linarith only [hD,hM₀])
  have hM : M ≤ Real.exp (4*Λ^2*l)*Q := by nlinarith only [hD,hG₀,hl.le]
  have hNorm : (∫ x, ‖fixedRankJet (exponentialFixedRank φ W) x‖^2 ∂round n) ≤ 2*G+2*Λ^2*M := by
    have hI := (Smoothing.round_param n).integrable
      ((fixedRankJet_continuous (exponentialFixedRank_smooth hφ hW)).norm.pow 2)
    have hJ : Integrable (fun x => ‖Real.exp (φ x) • fixedRankJet W x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        (((Real.continuous_exp.comp hφ.continuous).smul (fixedRankJet_continuous hW)).norm.pow 2)
    have hK : Integrable (fun x => ‖exponentialFixedRank φ W x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        ((exponentialFixedRank_smooth hφ hW).continuous.norm.pow 2)
    refine (integral_mono_ae hI ((hJ.const_mul (2:ℝ)).add (hK.const_mul (2*Λ^2))) ?_).trans_eq ?_
    · filter_upwards [round_support n] with x hx
      exact exponentialFixedRank_jet_sq_le hn hφ hW hΛ hx (hφG x hx)
    · change (∫ x,2*‖Real.exp (φ x) • fixedRankJet W x‖^2+2*Λ^2*‖exponentialFixedRank φ W x‖^2 ∂round n) = _
      rw [integral_add (hJ.const_mul (2:ℝ)) (hK.const_mul (2*Λ^2)),integral_const_mul,integral_const_mul]
  apply (sq_le_sq₀ (fixedRankRoundH1_nonneg t _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (fixedRankRoundL2_nonneg _))).1
  unfold fixedRankRoundH1 fixedRankRoundL2
  change (Real.sqrt ((∫ x,‖fixedRankJet (exponentialFixedRank φ W) x‖^2 ∂round n)+t⁻¹*M))^2 ≤
    (Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*Real.sqrt Q)^2
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hQ₀,
    ← Real.exp_natCast_mul]
  rw [show (2:ℕ)*(2*Λ^2*l) = 4*Λ^2*l by push_cast; ring]
  have hB := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*Λ^2+t⁻¹ by positivity)
  linarith only [hNorm,hG,hB,show Real.exp (4*Λ^2*l)*Q/l*2 =
    (2/l)*Real.exp (4*Λ^2*l)*Q by ring]

end YauGap.Selection
