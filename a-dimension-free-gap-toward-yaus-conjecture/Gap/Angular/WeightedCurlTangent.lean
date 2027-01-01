module

public import Gap.Angular.WeakCurlUniformCutoff
public import Gap.Angular.WeakCurlTangentTest
public import Gap.Angular.AmbientBandLocalization

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A scalar-weighted true normal curl is unchanged by the orthogonal
projection of its test to the three tangent slots. This also holds for a
bounded uniform limit of smooth scalar cutoffs. -/
theorem weighted_normalCurl_tangent_test (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d)
    {H : Amb n → ℝ} (hHm : AEStronglyMeasurable H (round n))
    (hHB : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1)
    (hApprox : ∀ δ > 0, ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, |χ x| ≤ 1) ∧ ∀ x, ‖x‖ = Real.sqrt n → |χ x-H x| ≤ δ)
    (F : SmoothRankThreeFields n) :
    (∫ x,H x*normalTensorSobolevPair ρ g A d F.val x ∂round n) =
      ∫ x,H x*normalTensorSobolevPair ρ g A d (rankThreeTangentProject F.val) x ∂round n := by
  let μ := round n
  let G := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  let U := normalTensorSobolevPair ρ g A d F.val
  let V := normalTensorSobolevPair ρ g A d G.val
  let P := weakNormalChargeTensor hn h hg
  have hUi : Integrable U μ := normalTensorSobolevPair_integrable h hg F
  have hVi : Integrable V μ := normalTensorSobolevPair_integrable h hg G
  have hPair (J : SmoothRankThreeFields n) :
      curlAgainstSmooth hn (smoothRankThree J) P =
        ∫ x,normalTensorSobolevPair ρ g A d J.val x ∂μ := by
    rw [← roundWeakCurl_eq (ht := zero_lt_one) (ht₁ := le_rfl),real_inner_comm]
    exact weakNormalCurl_pair hn h hg zero_lt_one le_rfl J
  have hSmooth {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
      (∫ x,χ x*U x ∂μ) = ∫ x,χ x*V x ∂μ := by
    have hEq (x : Amb n) (_ : ‖x‖ = Real.sqrt n) :
        rankThreeTangentProject (fun y ↦ χ y • F.val y) x = χ x • G.val x := by
      change rankThreePullback (proj x) (χ x • F.val x) =
        χ x • rankThreePullback (proj x) (F.val x)
      exact map_smul _ _ _
    have hUp := weakCurl_tangent_test hn (hχ.smul (smoothRankThree F)) P
    have hSame := curlAgainstSmooth_congr_round hn (rankThreeTangentProject_smooth (hχ.smul (smoothRankThree F)))
      (hχ.smul (smoothRankThree G)) hEq P
    have hRel := hUp.symm.trans hSame
    have hQ₁ := hPair (rankThreeSmoothMul hχ F)
    have hQ₂ := hPair (rankThreeSmoothMul hχ G)
    change curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P =
      ∫ x,normalTensorSobolevPair ρ g A d (fun y ↦ χ y • F.val y) x ∂μ at hQ₁
    change curlAgainstSmooth hn (hχ.smul (smoothRankThree G)) P =
      ∫ x,normalTensorSobolevPair ρ g A d (fun y ↦ χ y • G.val y) x ∂μ at hQ₂
    simp_rw [normalTensorSobolevPair_scalar_test] at hQ₁ hQ₂
    exact hQ₁.symm.trans (hRel.trans hQ₂)
  have hI {W : Amb n → ℝ} (hWi : Integrable W μ) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
      (hχB : ∀ x, |χ x| ≤ 1) : Integrable (fun x ↦ χ x*W x) μ :=
    hWi.bdd_mul hχ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hχB x)
  have hZero : |∫ x,H x*(U x-V x) ∂μ| ≤ 0 := by
    apply round_integral_uniform_cutoff_bound (hUi.sub hVi)
    intro δ hδ
    obtain ⟨χ,hχ,hχB,hClose⟩ := hApprox δ hδ
    refine ⟨χ,hχ,hχB,hClose,?_⟩
    change |∫ x,χ x*(U x-V x) ∂μ| ≤ 0
    simp_rw [mul_sub]
    rw [integral_sub (hI hUi hχ hχB) (hI hVi hχ hχB),hSmooth hχ,sub_self,abs_zero]
  simp_rw [mul_sub] at hZero
  rw [integral_sub (hUi.bdd_mul hHm hHB) (hVi.bdd_mul hHm hHB)] at hZero
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hZero (abs_nonneg _)))

end YauGap.Geometry
