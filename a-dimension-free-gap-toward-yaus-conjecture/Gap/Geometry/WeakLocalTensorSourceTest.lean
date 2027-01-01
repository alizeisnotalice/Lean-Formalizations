module

public import Gap.Geometry.CommonWeakCurlLoad
public import Gap.Geometry.CommonWeakCurvatureLoad
public import Gap.Geometry.NativePrimitiveDivTest
public import Gap.Geometry.TensorPrimitiveValueTest

/-! # The exact physical (M.17) distributional test on the three sources -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Recovery YauGap.Moving
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ g : Amb n → ℝ} {d : Amb n → Amb n} {A : Amb n → End n}

def localCurlTestTime (hn : 0 < n) (l : ℝ) (W : SmoothSymTangentTensorFields n) :=
  rankThreeHeatPrimitiveSingle hn l (roundCurlRankThree W.val)

def localCurrentTestTime (hn : 0 < n) (l : ℝ) (W : SmoothSymTangentTensorFields n) :=
  primitive hn l (divTensor W.val)

def localCurvatureTestTime (hn : 0 < n) (l : ℝ) (W : SmoothSymTangentTensorFields n) :=
  tensorHeatPrimitive hn l W.val

def localTensorWeakSourcesPair (hn : 0 < n) (l : ℝ) (ρ g : Amb n → ℝ)
    (A : Amb n → End n) (d : Amb n → Amb n) (W : SmoothSymTangentTensorFields n) : ℝ :=
  (1/2)*(∫ x, normalTensorSobolevPair ρ g A d (localCurlTestTime hn l W) x ∂round n) -
    (∫ x, ⟪A x (d x),localCurrentTestTime hn l W x⟫_ℝ ∂weighted ρ) +
    ∫ x, g x*curvatureLine A (localCurvatureTestTime hn l W) x ∂weighted ρ

set_option maxHeartbeats 1250000 in
theorem weakLocalCorrectedTensor_actual_source_pair (hn : 0 < n) (pair : SmoothPair ρ A)
    (hg : VolumeHOne g d) {t l : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hl : 0 ≤ l)
    (R : rankThreeSobolevSpace n t) (K : tensorSobolevSpace n t)
    (hR : ∀ W : SmoothTangent n, ⟪R,rankThreeSobolevJet n t (smoothEmbed n W)⟫_ℝ =
      ∫ x, ⟪A x (d x),W.val x⟫_ℝ ∂weighted ρ)
    (hK : TensorDistributionLoad K (tensorCurvatureSource (normalChargeTensor ρ A g))) :
    let C := roundWeakCurl hn (weakNormalChargeTensor hn pair hg) ht ht₁
    let J₁ := rankOneNativeJet hn zero_lt_one
      (rankThreeRescale n ht (rankThreeDistributionPrimitive hn ht hl R))
    let J₂ := (tensorRescale n ht (tensorDistributionPrimitive hn ht hl K)).val
    let X := rankThreeRescale n ht (rankThreeDistributionPrimitive hn ht hl C)
    let J₃ : rankThreeRoundH1JetClosure n :=
      ⟨X.val,(RankOne.rankThreeRoundH1JetClosure_eq n).symm ▸ X.property⟩
    ∀ W : SmoothSymTangentTensorFields n,
      ⟪weakLocalCorrectedTensor hn J₁ J₂ J₃,smoothSymTangentToLp W⟫_ℝ =
        localTensorWeakSourcesPair hn l ρ g A d W := by
  intro C J₁ J₂ X J₃ W
  rw [weakLocalCorrectedTensor_pair,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  let WC : SmoothRankThreeFields n :=
    ⟨roundCurlRankThree W.val,roundCurlRankThree_contDiff (smoothSymTangent W).1⟩
  let WK : SmoothTensorFields n := ⟨W.val,(smoothSymTangent W).1⟩
  have hCF : ⟪(J₃ : Lp (RankThreeValueJet n) 2 (round n)),curlTestJetLp W⟫_ℝ =
      ∫ x, normalTensorSobolevPair ρ g A d (localCurlTestTime hn l W) x ∂round n := by
    rw [← rankThreeValueTestLp_curl W]
    change ⟪(rankThreeRescale n ht (rankThreeDistributionPrimitive hn ht hl C)).val,rankThreeValueTestLp WC⟫_ℝ = _
    rw [rankThreePrimitive_value_test]
    exact weakNormalCurl_pair hn pair hg ht ht₁ _
  have hRF : ⟪localCurrentDerivativeLp n J₁,smoothSymTangentToLp W⟫_ℝ =
      -(∫ x, ⟪A x (d x),localCurrentTestTime hn l W x⟫_ℝ ∂weighted ρ) := by
    unfold J₁
    rw [nativePrimitive_divergence_test,hR]
    rfl
  have hKF : ⟪localCurvatureValueLp n J₂,smoothSymTangentToLp W⟫_ℝ =
      ∫ x, g x*curvatureLine A (localCurvatureTestTime hn l W) x ∂weighted ρ := by
    rw [← tensorVolumeValueTest_eq W]
    change ⟪localCurvatureValueLp n
      (tensorRescale n ht (tensorDistributionPrimitive hn ht hl K)).val,tensorVolumeValueTest WK⟫_ℝ = _
    rw [tensorPrimitive_value_test,hK]
    exact curvatureLine_roundPair hn pair _ _
  rw [hCF,hRF,hKF,localTensorWeakSourcesPair]
  rfl

end YauGap.Geometry
