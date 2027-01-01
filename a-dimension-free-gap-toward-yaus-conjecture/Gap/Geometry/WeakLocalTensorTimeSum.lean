module

public import Gap.Geometry.WeakCorrectedTensorGraph

/-! # Actual volume L² time sum for local corrected tensors of weak sources -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

theorem weakLocalCorrectedTensor_pair (hn : 0 < n) (J₁ : LocalCurrentJetLp n)
    (J₂ : LocalCurvatureJetLp n) (J₃ : rankThreeRoundH1JetClosure n)
    (W : SmoothSymTangentTensorFields n) :
    ⟪weakLocalCorrectedTensor hn J₁ J₂ J₃,smoothSymTangentToLp W⟫_ℝ =
      (1/2)*⟪(J₃ : Lp (RankThreeValueJet n) 2 (round n)),curlTestJetLp W⟫_ℝ +
      ⟪J₁,(localCurrentDerivativeLp n).adjoint (smoothSymTangentToLp W)⟫_ℝ +
      ⟪J₂,(localCurvatureValueLp n).adjoint (smoothSymTangentToLp W)⟫_ℝ := by
  unfold weakLocalCorrectedTensor
  rw [localSymProjection_pair,inner_add_left,inner_add_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hcurl := rankThreeWeakCurlAdjoint_pair hn J₃ W
  change ⟪(rankThreeWeakCurlAdjointCLM hn J₃).val,smoothSymTangentToLp W⟫_ℝ = _ at hcurl
  rw [hcurl]

set_option maxHeartbeats 950000 in
theorem weak_local_corrected_tensor_time_sum (hn : 0 < n) {ν : Measure ℝ}
    {J₁ : ℝ → LocalCurrentJetLp n} {J₂ : ℝ → LocalCurvatureJetLp n}
    {J₃ : ℝ → rankThreeRoundH1JetClosure n}
    (hm₁ : AEStronglyMeasurable J₁ ν) (hm₂ : AEStronglyMeasurable J₂ ν)
    (hm₃ : AEStronglyMeasurable J₃ ν)
    (hi₁ : Integrable (fun r => ‖J₁ r‖^2) ν) (hi₂ : Integrable (fun r => ‖J₂ r‖^2) ν)
    (hi₃ : Integrable (fun r => ‖J₃ r‖^2) ν)
    (S₁ : LocalCurrentJetLp n) (S₂ : LocalCurvatureJetLp n) (S₃ : rankThreeRoundH1JetClosure n)
    (hS₁ : ∀ X : LocalCurrentJetLp n, Integrable (fun r => ⟪J₁ r,X⟫_ℝ) ν ∧
      ⟪S₁,X⟫_ℝ = ∫ r, ⟪J₁ r,X⟫_ℝ ∂ν)
    (hS₂ : ∀ X : LocalCurvatureJetLp n, Integrable (fun r => ⟪J₂ r,X⟫_ℝ) ν ∧
      ⟪S₂,X⟫_ℝ = ∫ r, ⟪J₂ r,X⟫_ℝ ∂ν)
    (hS₃ : ∀ X : Lp (RankThreeValueJet n) 2 (round n),
      Integrable (fun r => ⟪(J₃ r : Lp (RankThreeValueJet n) 2 (round n)),X⟫_ℝ) ν ∧
      ⟪(S₃ : Lp (RankThreeValueJet n) 2 (round n)),X⟫_ℝ =
        ∫ r, ⟪(J₃ r : Lp (RankThreeValueJet n) 2 (round n)),X⟫_ℝ ∂ν) :
    let Z r := weakLocalCorrectedTensor hn (J₁ r) (J₂ r) (J₃ r)
    let Zsum := weakLocalCorrectedTensor hn S₁ S₂ S₃
    Integrable (fun r => ‖Z r‖^2) ν ∧
    (∫ r, ‖Z r‖^2 ∂ν) + ‖Zsum‖^2 ≤
      7*((∫ r, ‖J₁ r‖^2 ∂ν) + (∫ r, ‖J₂ r‖^2 ∂ν) + (∫ r, ‖J₃ r‖^2 ∂ν) +
        (‖S₁‖^2+‖S₂‖^2+‖S₃‖^2)) ∧
    ∀ W : SmoothSymTangentTensorFields n,
      Integrable (fun r => ⟪Z r,smoothSymTangentToLp W⟫_ℝ) ν ∧
      ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ r, ⟪Z r,smoothSymTangentToLp W⟫_ℝ ∂ν := by
  intro Z Zsum
  let L := (smoothTensorLTwoSpace n).subtypeL.comp (rankThreeWeakCurlAdjointCLM hn)
  have hm : AEStronglyMeasurable Z ν :=
    (localSymProjection n).continuous.comp_aestronglyMeasurable
      ((((L.continuous.comp_aestronglyMeasurable hm₃).const_smul (1/2 : ℝ)).add
        ((localCurrentDerivativeLp n).continuous.comp_aestronglyMeasurable hm₁)).add
          ((localCurvatureValueLp n).continuous.comp_aestronglyMeasurable hm₂))
  have hb₀ := (hi₁.add hi₂).add hi₃
  have hb := hb₀.const_mul 7
  have hp (r : ℝ) : ‖Z r‖^2 ≤ 7*(‖J₁ r‖^2+‖J₂ r‖^2+‖J₃ r‖^2) :=
    weakLocalCorrectedTensor_norm_sq hn (J₁ r) (J₂ r) (J₃ r)
  have hi : Integrable (fun r => ‖Z r‖^2) ν := hb.mono' (hm.norm.pow 2)
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp r)
  have hE := integral_mono hi hb hp
  rw [integral_const_mul] at hE
  change (∫ r, ‖Z r‖^2 ∂ν) ≤ 7 * (∫ r, ‖J₁ r‖^2+‖J₂ r‖^2+‖J₃ r‖^2 ∂ν) at hE
  have hi₁₂ : Integrable (fun r => ‖J₁ r‖^2+‖J₂ r‖^2) ν := hi₁.add hi₂
  have heI := integral_add hi₁₂ hi₃
  rw [integral_add hi₁ hi₂] at heI
  rw [heI] at hE
  refine ⟨hi,(add_le_add hE (weakLocalCorrectedTensor_norm_sq hn S₁ S₂ S₃)).trans_eq (by ring),?_⟩
  intro W
  let f₁ (r : ℝ) := ⟪J₁ r,(localCurrentDerivativeLp n).adjoint (smoothSymTangentToLp W)⟫_ℝ
  let f₂ (r : ℝ) := ⟪J₂ r,(localCurvatureValueLp n).adjoint (smoothSymTangentToLp W)⟫_ℝ
  let f₃ (r : ℝ) := ⟪(J₃ r : Lp (RankThreeValueJet n) 2 (round n)),curlTestJetLp W⟫_ℝ
  obtain ⟨hI₁,he₁⟩ := hS₁ ((localCurrentDerivativeLp n).adjoint (smoothSymTangentToLp W))
  obtain ⟨hI₂,he₂⟩ := hS₂ ((localCurvatureValueLp n).adjoint (smoothSymTangentToLp W))
  obtain ⟨hI₃,he₃⟩ := hS₃ (curlTestJetLp W)
  change Integrable f₁ ν at hI₁
  change Integrable f₂ ν at hI₂
  change Integrable f₃ ν at hI₃
  have hp (r : ℝ) : ⟪Z r,smoothSymTangentToLp W⟫_ℝ = (1/2)*f₃ r+f₁ r+f₂ r :=
    weakLocalCorrectedTensor_pair hn (J₁ r) (J₂ r) (J₃ r) W
  simp_rw [hp]
  refine ⟨((hI₃.const_mul _).add hI₁).add hI₂,?_⟩
  rw [show ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = _ from weakLocalCorrectedTensor_pair hn S₁ S₂ S₃ W,
    he₁,he₂,he₃]
  have hf₃ : Integrable (fun r => (1/2)*f₃ r) ν := hI₃.const_mul _
  have hf₃₁ : Integrable (fun r => (1/2)*f₃ r+f₁ r) ν := hf₃.add hI₁
  rw [integral_add hf₃₁ hI₂,integral_add hf₃ hI₁,integral_const_mul]

end YauGap.Geometry
