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

set_option maxHeartbeats 600000 in
/-- A bounded weak multiplier with a uniform gradient bound acts on every
physical rank-three jet, also before any tangential projection. -/
theorem weak_weighted_normal_curl_lipschitz_multiplier (hn : 0 < n) (h : SmoothPair ρ A)
    {t N G : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hN : 0 ≤ N) (hG : 0 ≤ G)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d)
    {ζ H : Amb n → ℝ} (hζm : AEStronglyMeasurable ζ (round n))
    (hζB : ∀ᵐ x ∂round n, ‖ζ x‖ ≤ 1)
    {dH : Amb n → Amb n} (hdH : ∀ x, ‖x‖ = Real.sqrt n → ‖dH x‖ ≤ G/Real.sqrt t)
    (hApprox : ∀ δ > 0, ∃ v : Amb n → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, |v x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n → |v x-H x| ≤ δ ∧ ‖gradS v x-dH x‖ ≤ δ)
    (hBound : ∀ F : SmoothRankThreeFields n,
      |∫ x,ζ x*normalTensorSobolevPair ρ g A d F.val x ∂round n| ≤ N*‖rankThreeSobolevJet n t F‖)
    (F : SmoothRankThreeFields n) :
    |∫ x,H x*(ζ x*normalTensorSobolevPair ρ g A d F.val x) ∂round n| ≤
      (2+G)*N*‖rankThreeSobolevJet n t F‖ := by
  let W := normalTensorSobolevPair ρ g A d F.val
  have hI : Integrable (fun x ↦ ζ x*W x) (round n) := (normalTensorSobolevPair_integrable h hg F).bdd_mul hζm hζB
  apply round_integral_uniform_cutoff_bound hI
  intro δ hδ
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  obtain ⟨v,hv,hvB,hvA⟩ := hApprox ε hε
  refine ⟨v,hv,hvB,(fun x hx ↦ (hvA x hx).1.trans (min_le_left _ _)),?_⟩
  let bound := G/Real.sqrt t+1
  have hA : 0 ≤ bound := by unfold bound; positivity
  have hV (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS v x‖ ≤ bound :=
    (norm_le_norm_sub_add (gradS v x) (dH x)).trans
      ((add_le_add ((hvA x hx).2.trans (min_le_right _ _)) (hdH x hx)).trans_eq (add_comm _ _))
  have hJet := rankThreeSmoothMul_jet_bound hn ht hv hA (fun x _ ↦ hvB x) hV F
  have hS : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
  have hL : 1+bound*Real.sqrt t ≤ 2+G := by
    unfold bound
    rw [add_mul,one_mul,div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr ht)]
    linarith only [hS]
  have hEq : (∫ x,v x*(ζ x*W x) ∂round n) =
      ∫ x,ζ x*normalTensorSobolevPair ρ g A d (rankThreeSmoothMul hv F).val x ∂round n := by
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change v x*(ζ x*W x) = ζ x*normalTensorSobolevPair ρ g A d (fun y ↦ v y • F.val y) x
      rw [normalTensorSobolevPair_scalar_test]
      unfold W
      ring
  rw [hEq]
  exact (hBound _).trans ((mul_le_mul_of_nonneg_left
    (hJet.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) hN).trans_eq (by ring))

end YauGap.Geometry
