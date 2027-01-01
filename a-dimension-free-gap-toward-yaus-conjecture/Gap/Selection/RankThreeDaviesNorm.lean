module

public import Gap.Selection.RankThreeDavies
public import Gap.Angular.TensorBochner

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def rankThreeRoundL2 (V : Amb n → RankThree n) : ℝ :=
  Real.sqrt (∫ x,‖V x‖^2 ∂round n)

def rankThreeRoundH1 (t : ℝ) (V : Amb n → RankThree n) : ℝ :=
  Real.sqrt ((∫ x, ‖rankThreeJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖V x‖^2 ∂round n))

def exponentialRankThree (φ : Amb n → ℝ) (V : Amb n → RankThree n) : Amb n → RankThree n :=
  fun x => Real.exp (φ x) • V x

theorem exponentialRankThree_smooth {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (exponentialRankThree φ V) :=
  (Real.contDiff_exp.comp hφ).smul hV

theorem rankThreeRoundL2_nonneg (V : Amb n → RankThree n) : 0 ≤ rankThreeRoundL2 V := Real.sqrt_nonneg _

theorem rankThreeRoundH1_nonneg (t : ℝ) (V : Amb n → RankThree n) : 0 ≤ rankThreeRoundH1 t V := Real.sqrt_nonneg _

private theorem norm_add_sq_le (E : Type*) [NormedAddCommGroup E] (u v : E) :
    ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

theorem exponentialRankThree_jet_sq_le (hn : 0 < n)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hB : ‖gradS φ x‖ ≤ Λ) :
    ‖rankThreeJet (exponentialRankThree φ V) x‖^2 ≤
      2*‖Real.exp (φ x) • rankThreeJet V x‖^2 +
      2*Λ^2*‖exponentialRankThree φ V x‖^2 := by
  have he : rankThreeJet (exponentialRankThree φ V) x =
      (Real.exp (φ x) • rankThreeJet V x) +
        (Real.exp (φ x) • rankThreeWeightJet φ (V x) x) :=
    (rankThreeJet_exp_mul hφ hV x).trans (smul_add _ _ _)
  have hJ : ‖Real.exp (φ x) • rankThreeWeightJet φ (V x) x‖ ≤
      Λ*‖exponentialRankThree φ V x‖ := by
    rw [exponentialRankThree,norm_smul,norm_smul,rankThreeWeightJet_norm hn φ (V x) hx]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (norm_nonneg (V x))) (norm_nonneg (Real.exp (φ x)))
    exact hh.trans_eq (by ring)
  have h := pow_le_pow_left₀ (norm_nonneg _) hJ 2
  rw [mul_pow] at h
  change _ ≤ Λ^2*‖exponentialRankThree φ V x‖^2 at h
  rw [he]
  exact (norm_add_sq_le _ _ _).trans (by linarith only [h])

theorem rankThreeRoundH1_weighted_heat (hn : 0 < n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    rankThreeRoundH1 t (exponentialRankThree φ (rankThreeRotationHeat hn (Real.toNNReal l) V)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2) * Real.exp (2*Λ^2*l) * rankThreeRoundL2 (exponentialRankThree φ V) := by
  let W := rankThreeRotationHeat hn (Real.toNNReal l) V
  let G := ∫ x,‖Real.exp (φ x) • rankThreeJet W x‖^2 ∂round n
  let M := ∫ x,‖exponentialRankThree φ W x‖^2 ∂round n
  let Q := ∫ x,‖exponentialRankThree φ V x‖^2 ∂round n
  have hW := rankThreeRotationHeat_contDiff hn (Real.toNNReal l) hV
  have hG₀ : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hM₀ : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hQ₀ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hD : M+l*G ≤ Real.exp (4*Λ^2*l)*Q := by
    simpa only [M,G,Q,W,exponentialRankThree] using rankThreeHeat_weighted_davies hn hV hφ hΛ hl.le hφG
  have hG : G ≤ Real.exp (4*Λ^2*l)*Q/l := (le_div_iff₀ hl).2 (by linarith only [hD,hM₀])
  have hM : M ≤ Real.exp (4*Λ^2*l)*Q := by nlinarith only [hD,hG₀,hl.le]
  have hNorm : (∫ x, ‖rankThreeJet (exponentialRankThree φ W) x‖^2 ∂round n) ≤ 2*G+2*Λ^2*M := by
    have hI := (Smoothing.round_param n).integrable
      ((rankThreeJet_continuous (exponentialRankThree_smooth hφ hW)).norm.pow 2)
    have hJ : Integrable (fun x => ‖Real.exp (φ x) • rankThreeJet W x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        (((Real.continuous_exp.comp hφ.continuous).smul (rankThreeJet_continuous hW)).norm.pow 2)
    have hK : Integrable (fun x => ‖exponentialRankThree φ W x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        ((exponentialRankThree_smooth hφ hW).continuous.norm.pow 2)
    refine (integral_mono_ae hI ((hJ.const_mul (2:ℝ)).add (hK.const_mul (2*Λ^2))) ?_).trans_eq ?_
    · filter_upwards [round_support n] with x hx
      exact exponentialRankThree_jet_sq_le hn hφ hW hΛ hx (hφG x hx)
    · change (∫ x,2*‖Real.exp (φ x) • rankThreeJet W x‖^2+2*Λ^2*‖exponentialRankThree φ W x‖^2 ∂round n) = _
      rw [integral_add (hJ.const_mul (2:ℝ)) (hK.const_mul (2*Λ^2)),integral_const_mul,integral_const_mul]
  apply (sq_le_sq₀ (rankThreeRoundH1_nonneg t _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (rankThreeRoundL2_nonneg _))).1
  unfold rankThreeRoundH1 rankThreeRoundL2
  change (Real.sqrt ((∫ x,‖rankThreeJet (exponentialRankThree φ W) x‖^2 ∂round n)+t⁻¹*M))^2 ≤
    (Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*Real.sqrt Q)^2
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hQ₀,
    ← Real.exp_natCast_mul]
  rw [show (2:ℕ)*(2*Λ^2*l) = 4*Λ^2*l by push_cast; ring]
  have hB := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*Λ^2+t⁻¹ by positivity)
  linarith only [hNorm,hG,hB,show Real.exp (4*Λ^2*l)*Q/l*2 =
    (2/l)*Real.exp (4*Λ^2*l)*Q by ring]

end YauGap.Selection
