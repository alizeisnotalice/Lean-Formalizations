module

public import Gap.Geometry.WeakCurlAdjoint
public import Gap.Core.RankOne.Graph
public import Gap.Selection.RotationTensorSummedH1Jet

/-! # The local corrected tensor on the three closed volume jet spaces -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

abbrev LocalCurrentJetLp (n : ℕ) := Lp (RankOne.ValueJet n) 2 (round n)
abbrev LocalCurvatureJetLp (n : ℕ) := Lp (TensorValueJet n) 2 (round n)

def localCurrentDerivativeLp (n : ℕ) :
    LocalCurrentJetLp n →L[ℝ] Lp (TensorCoordinates n) 2 (round n) :=
  (WithLp.sndL 2 ℝ (Amb n) (TensorCoordinates n)).compLpL 2 (round n)

def localCurvatureValueLp (n : ℕ) :
    LocalCurvatureJetLp n →L[ℝ] Lp (TensorCoordinates n) 2 (round n) :=
  (WithLp.fstL 2 ℝ (TensorCoordinates n) (TensorLieJet n)).compLpL 2 (round n)

theorem localCurrentDerivativeLp_bound (J : LocalCurrentJetLp n) :
    ‖localCurrentDerivativeLp n J‖ ≤ ‖J‖ := by
  let L := WithLp.sndL 2 ℝ (Amb n) (TensorCoordinates n)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by
    intro x
    change ‖x.snd‖ ≤ 1*‖x‖
    exact (WithLp.norm_snd_le (Amb n) x).trans_eq (one_mul _).symm)
  exact (L.norm_compLp_le J).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

theorem localCurvatureValueLp_bound (J : LocalCurvatureJetLp n) :
    ‖localCurvatureValueLp n J‖ ≤ ‖J‖ := by
  let L := WithLp.fstL 2 ℝ (TensorCoordinates n) (TensorLieJet n)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by
    intro x
    change ‖x.fst‖ ≤ 1*‖x‖
    exact (WithLp.norm_fst_le (TensorCoordinates n) x).trans_eq (one_mul _).symm)
  exact (L.norm_compLp_le J).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

def localSymProjection (n : ℕ) :
    Lp (TensorCoordinates n) 2 (round n) →L[ℝ] Lp (TensorCoordinates n) 2 (round n) := by
  let : CompleteSpace (smoothTensorLTwoSpace n) := (smoothTensorLTwoSpace_closed n).completeSpace_coe
  exact (smoothTensorLTwoSpace n).starProjection

theorem localSymProjection_norm (Z : Lp (TensorCoordinates n) 2 (round n)) :
    ‖localSymProjection n Z‖ ≤ ‖Z‖ := by
  let : CompleteSpace (smoothTensorLTwoSpace n) := (smoothTensorLTwoSpace_closed n).completeSpace_coe
  exact (smoothTensorLTwoSpace n).norm_starProjection_apply_le Z

theorem localSymProjection_mem (Z : Lp (TensorCoordinates n) 2 (round n)) :
    localSymProjection n Z ∈ smoothTensorLTwoSpace n := by
  let : CompleteSpace (smoothTensorLTwoSpace n) := (smoothTensorLTwoSpace_closed n).completeSpace_coe
  exact ((smoothTensorLTwoSpace n).orthogonalProjectionOnto Z).property

theorem localSymProjection_pair (Z : Lp (TensorCoordinates n) 2 (round n))
    (W : SmoothSymTangentTensorFields n) :
    ⟪localSymProjection n Z,smoothSymTangentToLp W⟫_ℝ = ⟪Z,smoothSymTangentToLp W⟫_ℝ := by
  let : CompleteSpace (smoothTensorLTwoSpace n) := (smoothTensorLTwoSpace_closed n).completeSpace_coe
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (smoothTensorLTwo n W) Z)

/-- A tensor with the three source terms of (M.17), interpreted via
the actual covariant derivative and the bounded volume curl adjoint. -/
def weakLocalCorrectedTensor (hn : 0 < n) (J₁ : LocalCurrentJetLp n)
    (J₂ : LocalCurvatureJetLp n) (J₃ : rankThreeRoundH1JetClosure n) :
    Lp (TensorCoordinates n) 2 (round n) :=
  localSymProjection n ((1/2 : ℝ) • (rankThreeWeakCurlAdjointCLM hn J₃).val +
    localCurrentDerivativeLp n J₁ + localCurvatureValueLp n J₂)

theorem weakLocalCorrectedTensor_norm (hn : 0 < n) (J₁ : LocalCurrentJetLp n)
    (J₂ : LocalCurvatureJetLp n) (J₃ : rankThreeRoundH1JetClosure n) :
    ‖weakLocalCorrectedTensor hn J₁ J₂ J₃‖ ≤ (3/2)*‖J₃‖+‖J₁‖+‖J₂‖ := by
  unfold weakLocalCorrectedTensor
  refine (localSymProjection_norm _).trans ?_
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (localCurvatureValueLp_bound J₂)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hCurl := mul_le_mul_of_nonneg_left (rankThreeWeakCurlAdjoint_bound hn J₃) (by norm_num : (0 : ℝ) ≤ 1/2)
  change (1/2)*‖(rankThreeWeakCurlAdjointCLM hn J₃).val‖ ≤ (1/2)*(3*‖J₃‖) at hCurl
  have h := add_le_add (add_le_add hCurl (localCurrentDerivativeLp_bound J₁)) (le_refl ‖J₂‖)
  exact h.trans_eq (by ring)

theorem weakLocalCorrectedTensor_norm_sq (hn : 0 < n) (J₁ : LocalCurrentJetLp n)
    (J₂ : LocalCurvatureJetLp n) (J₃ : rankThreeRoundH1JetClosure n) :
    ‖weakLocalCorrectedTensor hn J₁ J₂ J₃‖^2 ≤ 7*(‖J₁‖^2+‖J₂‖^2+‖J₃‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (weakLocalCorrectedTensor_norm hn J₁ J₂ J₃) 2).trans ?_
  nlinarith [sq_nonneg ((3/2)*‖J₃‖-‖J₁‖),sq_nonneg ((3/2)*‖J₃‖-‖J₂‖),
    sq_nonneg (‖J₁‖-‖J₂‖),sq_nonneg ‖J₁‖,sq_nonneg ‖J₂‖,sq_nonneg ‖J₃‖]

end YauGap.Geometry
