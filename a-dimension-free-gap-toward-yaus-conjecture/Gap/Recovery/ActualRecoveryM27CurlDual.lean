module

public import Gap.Recovery.ActualRecoveryM27LocalCurlBound
public import Gap.Selection.RankThreeTangentDual
public import Gap.Geometry.CommonCurlAssemble

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- The covariant bound for all true tangent test fields controls the
actual weak curl Riesz representative in the rotation-jet completion. -/
theorem recovery_actual_curl_dual_norm (hn : 0<n)
    (pair : SmoothPair ρ A) {g : Amb n→ℝ} {dg : Amb n→Amb n}
    (hg : VolumeHOne g dg) {t N : ℝ} (ht : 0<t) (ht₁ : t≤1) (hN : 0≤N)
    (hBound : ∀ Y : Amb n→RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      |∫ x,normalTensorSobolevPair ρ g A dg Y x ∂round n|≤
      N*Real.sqrt (∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    ‖roundWeakCurl hn (weakNormalChargeTensor hn pair hg) ht ht₁‖≤N := by
  let Z := roundWeakCurl hn (weakNormalChargeTensor hn pair hg) ht ht₁
  let j := rankThreeSobolevJet n t
  have h : ∀ F, |⟪Z,j F⟫_ℝ|≤N*‖j F‖ := by
    intro F
    let P := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
    have hP := rankThreeTangentProject_tangent hn F.val
    have hW : ⟪Z,j F⟫_ℝ=⟪Z,j P⟫_ℝ := by
      rw [← real_inner_comm Z (j F),← real_inner_comm Z (j P)]
      simp only [Z,j,roundWeakCurl_eq]
      exact (weakCurl_tangent_test hn (smoothRankThree F) (weakNormalChargeTensor hn pair hg)).symm
    rw [hW,weakNormalCurl_pair hn pair hg ht ht₁ P]
    have hB := hBound P.val (smoothRankThree P) hP
    have hNorm := rankThreeCovariantHOne_project_le hn ht ht₁ F
    have hE : Real.sqrt (∫ x,t⁻¹*‖P.val x‖^2+rankThreeGradientSq P.val x ∂round n)=
        rankThreeCovariantHOne t (rankThreeTangentProject F.val) := by
      unfold rankThreeCovariantHOne
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change t⁻¹*‖rankThreeTangentProject F.val x‖^2+rankThreeGradientSq (rankThreeTangentProject F.val) x=
        rankThreeGradientSq (rankThreeTangentProject F.val) x+t⁻¹*‖rankThreeTangentProject F.val x‖^2
      ring
    exact hB.trans (mul_le_mul_of_nonneg_left (hE.trans_le hNorm) hN)
  have hClosed : IsClosed {y : rankThreeSobolevSpace n t| |⟪Z,y⟫_ℝ|≤N*‖y‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hSubset : range j⊆{y : rankThreeSobolevSpace n t| |⟪Z,y⟫_ℝ|≤N*‖y‖} := by
    rintro _ ⟨F,rfl⟩
    exact h F
  have hSelf : |⟪Z,Z⟫_ℝ|≤N*‖Z‖ := closure_minimal hSubset hClosed (rankThreeSobolevJet_dense n t Z)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hSelf
  by_cases hZ : 0<‖Z‖
  · exact le_of_mul_le_mul_right hSelf hZ
  · exact (le_of_not_gt hZ).trans hN

/-- P:17 remains the same multiplier at any shorter physical primitive
endpoint. This preserves the required uniformity over every positive
dyadic interval in r. -/
theorem recovery_shorter_multiplier {t l C : ℝ} (hl : 0<l) (hlt : l≤t) (hC : 0≤C)
    {dη : Amb n→Amb n}
    (hMul : ∀ {Y : Amb n→ℝ}, ContDiff ℝ ∞ Y →
      (∫ x,Y x^2*‖dη x‖^2 ∂round n)≤C*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n)) :
    ∀ {Y : Amb n→ℝ}, ContDiff ℝ ∞ Y →
      (∫ x,Y x^2*‖dη x‖^2 ∂round n)≤C*(∫ x,l⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n) := by
  intro Y hY
  apply (hMul hY).trans
  apply mul_le_mul_of_nonneg_left _ hC
  have hI (q : ℝ) : Integrable (fun x=>q⁻¹*Y x^2+‖gradS Y x‖^2) (round n) :=
    (Smoothing.round_param n).integrable (((hY.continuous.pow 2).const_mul q⁻¹).add
      ((contDiff_gradS hY).continuous.norm.pow 2))
  apply integral_mono (hI t) (hI l)
  intro x
  change t⁻¹*Y x^2+‖gradS Y x‖^2≤l⁻¹*Y x^2+‖gradS Y x‖^2
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hl hlt) (sq_nonneg _)

end YauGap.Recovery
