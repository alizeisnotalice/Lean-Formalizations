module

public import Gap.Angular.WeakCurlUniformCutoff
public import Gap.Angular.UniformSmoothComposition
public import Gap.Angular.RankThreeLTwoMultiplier
public import Gap.Angular.CommonPrimitiveGlobalMultiplier

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A cutoff supported where the outer localization equals one acts on
the true curl through smooth approximants with a square-integrable
gradient multiplier. -/
theorem weak_normal_curl_cutoff_from_gradient_multiplier (hn : 0 < n) (h : SmoothPair ρ A)
    {t M : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hM : 0 ≤ M)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d)
    {ζ H : Amb n → ℝ} (hζm : AEStronglyMeasurable ζ (round n))
    (hζB : ∀ᵐ x ∂round n, ‖ζ x‖ ≤ 1)
    (hζH : ∀ᵐ x ∂round n, ζ x*H x = H x)
    {dH : Amb n → Amb n} (hdH : MemLp dH 2 (round n))
    (hApprox : ∀ δ > 0, ∃ v : Amb n → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, |v x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n → |v x-H x| ≤ δ ∧ ‖gradS v x-dH x‖ ≤ δ)
    (z : rankThreeSobolevSpace n t)
    (hz : ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,z⟫_ℝ =
      ∫ x,ζ x*normalTensorSobolevPair ρ g A d F.val x ∂round n)
    (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val)
    (hCost : (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) ≤ M*‖rankThreeSobolevJet n t F‖^2) :
    |∫ x,H x*normalTensorSobolevPair ρ g A d F.val x ∂round n| ≤
      (‖z‖*Real.sqrt (6+4*M))*‖rankThreeSobolevJet n t F‖ := by
  let μ := round n
  let N := Real.sqrt (6+4*M)
  let W := normalTensorSobolevPair ρ g A d F.val
  have hI : Integrable (fun x ↦ ζ x*W x) μ := (normalTensorSobolevPair_integrable h hg F).bdd_mul hζm hζB
  have he : (∫ x,H x*W x ∂μ) = ∫ x,H x*(ζ x*W x) ∂μ := by
    apply integral_congr_ae
    exact hζH.mono fun x hx ↦ by
      change H x*W x = H x*(ζ x*W x)
      rw [← mul_assoc,mul_comm (H x) (ζ x),hx]
  change |(∫ x,H x*W x ∂μ)| ≤ _
  rw [he]
  apply round_integral_uniform_cutoff_bound hI
  intro δ hδ
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  obtain ⟨v,hv,hvB,hApproxV⟩ := hApprox ε hε
  refine ⟨v,hv,hvB,(fun x hx ↦ (hApproxV x hx).1.trans (min_le_left _ _)),?_⟩
  have hJet := rankThreeSmoothMul_of_gradient_approx hn ht ht₁ hv (fun x _ ↦ hvB x)
    hdH (fun x hx ↦ (hApproxV x hx).2.trans (min_le_right _ _)) F hFT hCost
  let G := rankThreeSmoothMul hv F
  have hJ : ‖rankThreeSobolevJet n t G‖ ≤ N*‖rankThreeSobolevJet n t F‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold N; positivity)).1
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hJet
  have hP := hz G
  change ⟪rankThreeSobolevJet n t G,z⟫_ℝ =
    ∫ x,ζ x*normalTensorSobolevPair ρ g A d (fun y ↦ v y • F.val y) x ∂μ at hP
  simp_rw [normalTensorSobolevPair_scalar_test] at hP
  have hEq : (∫ x,v x*(ζ x*W x) ∂μ) = ⟪rankThreeSobolevJet n t G,z⟫_ℝ := by
    rw [hP]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by unfold W; ring)
  rw [hEq]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans_eq (by unfold N; ring))

end YauGap.Geometry
