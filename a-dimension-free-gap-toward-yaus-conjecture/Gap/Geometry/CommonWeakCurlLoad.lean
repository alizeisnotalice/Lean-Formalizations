module

public import Gap.Angular.WeakRoundCurlDual
public import Gap.Angular.WeakCurlProductRule
public import Gap.Selection.RankThreeSupportedDistribution
public import Gap.Core.Components.LogTime

/-! # The actual weak curl of the localized normal-charge tensor -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ g : Amb n → ℝ} {A : Amb n → End n} {d : Amb n → Amb n}

noncomputable def normalTensorSobolevPair (ρ g : Amb n → ℝ) (A : Amb n → End n)
    (d : Amb n → Amb n) (F : Amb n → RankThree n) (x : Amb n) :=
  (g x*ρ x)*⟪F x,roundCurlRankThree (complement A) x⟫_ℝ +
    ⟪ρ x • d x+g x • gradS ρ x,wedgeTestVector (complement A x) (F x)⟫_ℝ

theorem weak_normal_charge_tensor_exists (hn : 0 < n) (pair : SmoothPair ρ A) (hg : VolumeHOne g d) :
    ∃ Z : smoothTensorLTwoSpace n,
      (Z.val =ᵐ[round n] fun x => tensorCoordinates (normalChargeTensor ρ A g x)) ∧
      ∀ F : SmoothRankThreeFields n,
        curlAgainstSmooth hn (smoothRankThree F) Z =
          ∫ x, normalTensorSobolevPair ρ g A d F.val x ∂round n := by
  let T := smoothComplementTensor hn pair
  obtain ⟨Z,hZ,hCurl⟩ := weak_round_curl_sobolev_product hn T (volumeHOne_mul_smooth hg pair.1)
  refine ⟨Z,hZ.mono fun x hx => ?_,?_⟩
  · rw [hx]
    change (g x*ρ x) • tensorCoordinates (complement A x) =
      tensorCoordinates ((ρ x*g x) • complement A x)
    rw [map_smul,mul_comm]
  · intro F
    exact hCurl F.val (smoothRankThree F)

def weakNormalChargeTensor (hn : 0 < n) (pair : SmoothPair ρ A) (hg : VolumeHOne g d) :
    smoothTensorLTwoSpace n := (weak_normal_charge_tensor_exists hn pair hg).choose

theorem weakNormalChargeTensor_ae (hn : 0 < n) (pair : SmoothPair ρ A) (hg : VolumeHOne g d) :
    (weakNormalChargeTensor hn pair hg).val =ᵐ[round n] fun x => tensorCoordinates (normalChargeTensor ρ A g x) :=
  (weak_normal_charge_tensor_exists hn pair hg).choose_spec.1

theorem weakNormalCurl_pair (hn : 0 < n) (pair : SmoothPair ρ A) (hg : VolumeHOne g d)
    {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (F : SmoothRankThreeFields n) :
    ⟪roundWeakCurl hn (weakNormalChargeTensor hn pair hg) hl hl₁,rankThreeSobolevJet n l F⟫_ℝ =
      ∫ x, normalTensorSobolevPair ρ g A d F.val x ∂round n := by
  rw [real_inner_comm,roundWeakCurl_eq]
  exact (weak_normal_charge_tensor_exists hn pair hg).choose_spec.2 F

theorem weakNormalCurl_support (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (hg : VolumeHOne g d)
    {I : Set (Amb n)}
    (hgS : ∀ᵐ x ∂weighted ρ, x ∉ I → g x = 0)
    (hdS : ∀ᵐ x ∂weighted ρ, x ∉ I → d x = 0)
    {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) :
    RankThreeDistributionSupported (roundWeakCurl hn (weakNormalChargeTensor hn pair hg) hl hl₁)
      {x | ‖x‖ = Real.sqrt n ∧ x ∈ I} := by
  intro F hF
  rw [weakNormalCurl_pair]
  have hAC : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  rw [← integral_zero (μ := round n) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [round_support n,hAC hgS,hAC hdS] with x hx hG hD
  by_cases hI : x ∈ I
  · have hx' : x ∈ Metric.sphere (0 : Amb n) (Real.sqrt n) := by rwa [Metric.mem_sphere,dist_zero_right]
    have hX : F.val x = 0 := (hF x ⟨hx,hI⟩).eq_of_nhdsWithin hx'
    have hW (T : End n) : wedgeTestVector T (0 : RankThree n) = 0 := by
      apply ext_inner_right ℝ
      intro z
      rw [inner_zero_left,real_inner_comm,wedgeTestVector_pair]
      simp
    simp [normalTensorSobolevPair,hX,hW]
  · simp [normalTensorSobolevPair,hG hI,hD hI]

end YauGap.Geometry
