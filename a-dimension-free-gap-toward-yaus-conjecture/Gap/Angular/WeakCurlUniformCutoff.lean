module

public import Gap.Geometry.CommonCurlProductM10
public import Gap.Angular.UniformIntegralPairing

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- For weak first-order data the curl load is pointwise linear in its
rank-three test, so a scalar multiplier on the test is undifferentiated. -/
theorem normalTensorSobolevPair_scalar_test {g : Amb n → ℝ} {d : Amb n → Amb n}
    (F : Amb n → RankThree n) (χ : Amb n → ℝ) (x : Amb n) :
    normalTensorSobolevPair ρ g A d (fun y ↦ χ y • F y) x =
      χ x*normalTensorSobolevPair ρ g A d F x := by
  unfold normalTensorSobolevPair
  simp only [wedgeTestVector_pair,real_inner_smul_left]
  ring

/-- A pairing against an integrable spherical load passes to the limit
under bounded uniform approximation on the round sphere. -/
theorem round_integral_uniform_cutoff_bound {W H : Amb n → ℝ} (hW : Integrable W (round n))
    {K : ℝ} (hApprox : ∀ δ > 0, ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, |χ x| ≤ 1) ∧ (∀ x, ‖x‖ = Real.sqrt n → |χ x-H x| ≤ δ) ∧
      |(∫ x,χ x*W x ∂round n)| ≤ K) :
    |(∫ x,H x*W x ∂round n)| ≤ K := by
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hLim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose χ hχ hB hClose hEst using fun j ↦ hApprox (δ j) (hδ j)
  have hPoint : ∀ᵐ x ∂round n, Tendsto (fun j ↦ χ j x) atTop (𝓝 (H x)) := by
    filter_upwards [round_support n] with x hx
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ ↦ dist_nonneg) (fun j ↦ by rw [Real.dist_eq]; exact hClose j x hx)
  have hConv := round_integral_inner_of_ae_uniform_bound hW
    (fun j ↦ (hχ j).continuous.aestronglyMeasurable) zero_le_one
    (fun j ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB j x) hPoint
  have hConv' : Tendsto (fun j ↦ ∫ x,χ j x*W x ∂round n) atTop (𝓝 (∫ x,H x*W x ∂round n)) := by
    simpa only [Real.inner_apply,mul_comm (W _)] using hConv
  exact le_of_tendsto hConv'.abs (Eventually.of_forall hEst)

/-- An actual weak curl pairing with bounded scalar multipliers passes to the
limit under uniform approximation on the physical round sphere. -/
theorem normalTensorSobolevPair_uniform_cutoff_bound (h : SmoothPair ρ A)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d)
    (F : SmoothRankThreeFields n) {H : Amb n → ℝ} (_hHm : AEStronglyMeasurable H (round n))
    {K : ℝ} (hApprox : ∀ δ > 0, ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, |χ x| ≤ 1) ∧ (∀ x, ‖x‖ = Real.sqrt n → |χ x-H x| ≤ δ) ∧
      |(∫ x,χ x*normalTensorSobolevPair ρ g A d F.val x ∂round n)| ≤ K) :
    |(∫ x,H x*normalTensorSobolevPair ρ g A d F.val x ∂round n)| ≤ K := by
  exact round_integral_uniform_cutoff_bound (normalTensorSobolevPair_integrable h hg F) hApprox

/-- Pointwise scalar multiplication of the genuine normal curl is linear
in any smooth rank-three test. -/
def weakNormalCurlWithWeightOnTests (ρ g : Amb n → ℝ) (A : Amb n → End n) (d : Amb n → Amb n)
    (H : Amb n → ℝ) (_hn : 0 < n) (h : SmoothPair ρ A) (hg : VolumeHOne g d)
    (hHm : AEStronglyMeasurable H (round n)) (hHb : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1) :
    SmoothRankThreeFields n →ₗ[ℝ] ℝ where
  toFun F := ∫ x,H x*normalTensorSobolevPair ρ g A d F.val x ∂round n
  map_add' := by
    intro F G
    have hI (U : SmoothRankThreeFields n) : Integrable
        (fun x ↦ H x*normalTensorSobolevPair ρ g A d U.val x) (round n) :=
      (normalTensorSobolevPair_integrable h hg U).bdd_mul hHm hHb
    have he (x : Amb n) : normalTensorSobolevPair ρ g A d (F.val+G.val) x =
        normalTensorSobolevPair ρ g A d F.val x+normalTensorSobolevPair ρ g A d G.val x := by
      unfold normalTensorSobolevPair
      simp only [Pi.add_apply,inner_add_left,wedgeTestVector_pair]
      ring
    change (∫ x,H x*normalTensorSobolevPair ρ g A d (F.val+G.val) x ∂round n) = _
    simp_rw [he,mul_add]
    exact integral_add (hI F) (hI G)
  map_smul' := by
    intro r F
    change (∫ x,H x*normalTensorSobolevPair ρ g A d (r • F.val) x ∂round n) =
      r*(∫ x,H x*normalTensorSobolevPair ρ g A d F.val x ∂round n)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      have he := normalTensorSobolevPair_scalar_test (ρ := ρ) (A := A) (g := g) (d := d)
        F.val (fun _ ↦ r) x
      change normalTensorSobolevPair ρ g A d (r • F.val) x = _ at he
      dsimp only
      rw [he]
      ring

end YauGap.Geometry
