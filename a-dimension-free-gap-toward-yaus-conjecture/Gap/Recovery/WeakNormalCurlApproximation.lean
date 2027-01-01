module

public import Gap.Angular.PhysicalCurlGraph
public import Gap.Recovery.SingleTimeAngular
public import Gap.Recovery.AnnulusWeakDual

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

def weakAnnulusNormalCurl (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (u : Lp ℝ 2 (round n)) (du : Lp (Amb n) 2 (round n)) :
    Lp (RankThree n) 2 (round n) :=
  roundProductCurlLp (smoothTensorScalarMul h.1 (smoothComplementTensor hn h)) u du

theorem weakAnnulusNormalCurl_continuous (hn : 0 < n) {ρ : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) :
    Continuous (Function.uncurry (weakAnnulusNormalCurl hn h)) := by
  let T := smoothTensorScalarMul h.1 (smoothComplementTensor hn h)
  unfold weakAnnulusNormalCurl roundProductCurlLp Function.uncurry
  exact ((roundContinuousFiber (roundScalarCurlColumn T) (roundScalarCurlColumn_continuous T)).continuous.comp
    continuous_fst).add
    ((roundContinuousFiber (fun x => wedgeFirstCLM (T.val x))
      (wedgeFirstCLM_continuous.comp (smoothSymTangent T).1.continuous)).continuous.comp continuous_snd)

theorem weakAnnulusNormalCurl_smooth_ae (hn : 0 < n) {ρ f : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) :
    let μ := round n
    let F := (memLp_roundSupport (round_support n) hf.continuous).toLp f
    let dF := (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).toLp (gradS f)
    weakAnnulusNormalCurl hn h F dF =ᵐ[μ] roundCurlRankThree (normalChargeTensor ρ A f) := by
  intro μ F dF
  let T := smoothTensorScalarMul h.1 (smoothComplementTensor hn h)
  have hz : weakAnnulusNormalCurl hn h F dF = smoothTensorCurlToLp (smoothTensorScalarMul hf T) :=
    roundProductCurlLp_smooth_eq hn T hf
  have hVal : (smoothTensorScalarMul hf T).val = normalChargeTensor ρ A f := by
    funext x
    change f x • (ρ x • complement A x) = (ρ x*f x) • complement A x
    rw [smul_smul,mul_comm]
  rw [hz]
  exact (smoothTensorCurlToLp_ae _).trans (hVal ▸ EventuallyEq.rfl)

theorem weakNormalCurl_dual_stable (hn : 0 < n) {ρ f : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) {l K : ℝ} (hl : 0 < l)
    (C : Lp (RankThree n) 2 (round n))
    (hDual : ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n C Y)^2 ≤ K*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    let F := (memLp_roundSupport (round_support n) hf.continuous).toLp f
    let dF := (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).toLp (gradS f)
    ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n (roundCurlRankThree (normalChargeTensor ρ A f)) Y)^2 ≤
        (2*K+2*l*‖weakAnnulusNormalCurl hn h F dF-C‖^2)*
          (∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  intro F dF Y hY hTan
  let μ := round n
  let C₁ := weakAnnulusNormalCurl hn h F dF
  let V := C₁-C
  let Y₂ := (memLp_roundSupport (round_support n) hY.continuous).toLp Y
  let E := ∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂μ
  have hCY (T : Lp (RankThree n) 2 μ) : ⟪T,Y₂⟫_ℝ = roundRankThreePair n T Y := by
    rw [L2.inner_def,roundRankThreePair]
    apply integral_congr_ae
    exact (MemLp.coeFn_toLp _).mono fun x hx => by
      change ⟪T x,Y₂ x⟫_ℝ = _
      rw [hx]
  have hC₁ : ⟪C₁,Y₂⟫_ℝ = roundRankThreePair n (roundCurlRankThree (normalChargeTensor ρ A f)) Y := by
    rw [hCY]
    apply integral_congr_ae
    exact (weakAnnulusNormalCurl_smooth_ae hn h hf).mono fun x hx => by
      change ⟪C₁ x,Y x⟫_ℝ = _
      rw [hx]
  have hT : ‖Y₂‖^2 ≤ l*E := by
    rw [norm_sq_toLp]
    unfold E
    have hi : Integrable (fun x => ‖Y x‖^2) μ := round_integrable_of_continuous (hY.continuous.norm.pow 2)
    have hD : Integrable (rankThreeGradientSq Y) μ :=
      round_integrable_of_continuous (rankThreeGradientSq_continuous hY)
    have hD₀ : 0 ≤ ∫ x,rankThreeGradientSq Y x ∂μ := integral_nonneg fun x => by unfold rankThreeGradientSq; positivity
    have hAdd : (∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂μ) =
        l⁻¹*(∫ x,‖Y x‖^2 ∂μ)+(∫ x,rankThreeGradientSq Y x ∂μ) := by
      rw [← integral_const_mul]
      exact integral_add (hi.const_mul _) hD
    rw [hAdd,mul_add,← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hl.le hD₀)
  have hS := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm V Y₂) 2
  rw [sq_abs,mul_pow] at hS
  have hS' := hS.trans (mul_le_mul_of_nonneg_left hT (sq_nonneg ‖V‖))
  have hK := hDual Y hY hTan
  rw [← hCY] at hK
  have hBalance : (⟪C₁,Y₂⟫_ℝ)^2 ≤ (2*K+2*l*‖V‖^2)*E := by
    have ha : ⟪C₁,Y₂⟫_ℝ = ⟪C,Y₂⟫_ℝ+⟪V,Y₂⟫_ℝ := by
      unfold V
      rw [inner_sub_left]
      ring
    rw [ha]
    nlinarith only [hK,hS',sq_nonneg (⟪C,Y₂⟫_ℝ-⟪V,Y₂⟫_ℝ)]
  rw [hC₁] at hBalance
  exact hBalance

end YauGap.Recovery
