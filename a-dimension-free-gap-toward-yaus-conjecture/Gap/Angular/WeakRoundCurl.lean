module

public import Gap.Angular.LocalCurlSource
public import Gap.Geometry.CurlAdjointVolume
public import Gap.Geometry.WeakLocalTensorSum
public import Gap.Selection.RankThreeScaledJetSpace

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

theorem roundCurlRankThree_add_fields {W Z : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z) (x : Amb n) :
    roundCurlRankThree (W+Z) x = roundCurlRankThree W x+roundCurlRankThree Z x := by
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_add]
  simp only [roundCurlRankThree_pair]
  exact roundTensorCurl_add hW hZ x a b c

theorem roundCurlRankThree_smul_field (a : ℝ) (W : Amb n → End n) (x : Amb n) :
    roundCurlRankThree (a • W) x = a • roundCurlRankThree W x := by
  apply rankThree_ext
  intro u v w
  rw [rankThreePair_smul]
  simp only [roundCurlRankThree_pair]
  exact roundTensorCurl_const_smul a W x u v w

def smoothTensorLTwoSpace (n : ℕ) : Submodule ℝ (Lp (TensorCoordinates n) 2 (round n)) :=
  (smoothSymTangentToLpLinear n).range.topologicalClosure

theorem smoothTensorLTwoSpace_closed (n : ℕ) : IsClosed (↑(smoothTensorLTwoSpace n) : Set (Lp (TensorCoordinates n) 2 (round n))) :=
  Submodule.isClosed_topologicalClosure _

def smoothTensorLTwo (n : ℕ) : SmoothSymTangentTensorFields n →ₗ[ℝ] smoothTensorLTwoSpace n :=
  (smoothSymTangentToLpLinear n).codRestrict _ (fun W ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ W))

theorem smoothTensorLTwo_dense (n : ℕ) : DenseRange (smoothTensorLTwo n) := by
  intro x
  rw [closure_subtype]
  have hR : Subtype.val '' Set.range (smoothTensorLTwo n) =
      Set.range (smoothSymTangentToLpLinear n) := by rw [← Set.range_comp]; rfl
  rw [hR]
  exact x.property

def curlTestOnTensor (hn : 0 < n) {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) :
    SmoothSymTangentTensorFields n →ₗ[ℝ] ℝ where
  toFun W := roundRankThreePair n F (roundCurlRankThree W.val)
  map_add' := by
    intro W Z
    unfold roundRankThreePair
    change (∫ x,⟪F x,roundCurlRankThree (W.val+Z.val) x⟫_ℝ ∂round n) = _
    simp only [roundCurlRankThree_add_fields (smoothSymTangent W).1 (smoothSymTangent Z).1,inner_add_right]
    apply integral_add <;>
      exact (isotropic_round_stress hn).integrable
        (hF.continuous.inner (roundCurlRankThree_contDiff (smoothSymTangent _).1).continuous)
  map_smul' := by
    intro a W
    change (∫ x,⟪F x,roundCurlRankThree (a • W.val) x⟫_ℝ ∂round n) = _
    simp only [roundCurlRankThree_smul_field,real_inner_smul_right,integral_const_mul,smul_eq_mul]
    rfl

theorem curlTestOnTensor_bound (hn : 0 < n) {F : Amb n → RankThree n}
    (hF : ContDiff ℝ ∞ F) (W : SmoothSymTangentTensorFields n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    |curlTestOnTensor hn hF W| ≤ 3*rankThreeRoundH1 t F*‖smoothTensorLTwo n W‖ := by
  let M := ∫ x,‖F x‖^2 ∂round n
  let E := ∫ x,rankThreeLieEnergy F x ∂round n
  let J := rankThreeRoundH1 t F
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hE : 0 ≤ E := integral_nonneg fun x ↦ by unfold rankThreeLieEnergy; positivity
  have hInv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht₁
  have hOne : M ≤ t⁻¹*M := by
    have he := mul_le_mul_of_nonneg_right hInv hM
    simpa only [one_mul] using he
  have hMSq : Real.sqrt M ≤ J := by
    unfold J rankThreeRoundH1
    simp only [rankThreeJet_normSq]
    exact Real.sqrt_le_sqrt (hOne.trans (le_add_of_nonneg_left hE))
  have hESq : Real.sqrt E ≤ J := by
    unfold J rankThreeRoundH1
    simp only [rankThreeJet_normSq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ht.le) hM))
  have hh := round_curl_pair_volume_bound hn hF (smoothSymTangent W).1
    (smoothSymTangent W).2.1 (smoothSymTangent W).2.2
  change |curlTestOnTensor hn hF W| ≤ (Real.sqrt M+2*Real.sqrt E)*
    Real.sqrt (∫ x,hsSq (W.val x) ∂round n) at hh
  have hN : Real.sqrt (∫ x,hsSq (W.val x) ∂round n) = ‖smoothTensorLTwo n W‖ := by
    rw [← smoothSymTangentToLp_normSq,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [hN] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hMSq,hESq]) (norm_nonneg _))

set_option maxHeartbeats 450000 in
theorem exists_curlAgainstSmooth (hn : 0 < n) {F : Amb n → RankThree n}
    (hF : ContDiff ℝ ∞ F) :
    ∃ R : Lp (TensorCoordinates n) 2 (round n), ‖R‖ ≤ 3*rankThreeRoundH1 1 F ∧
      ∀ W, ⟪smoothSymTangentToLp W,R⟫_ℝ = curlTestOnTensor hn hF W := by
  have hB : 0 ≤ 3*rankThreeRoundH1 1 F := by unfold rankThreeRoundH1; positivity
  have hBound (W : SmoothSymTangentTensorFields n) :
      |curlTestOnTensor hn hF W| ≤ 3*rankThreeRoundH1 1 F*‖smoothSymTangentToLpLinear n W‖ :=
    curlTestOnTensor_bound hn hF W zero_lt_one le_rfl
  exact exists_hilbert_test_of_linear_bound
    (D := SmoothSymTangentTensorFields n) (H := Lp (TensorCoordinates n) 2 (round n))
    (smoothSymTangentToLpLinear n) (curlTestOnTensor hn hF) hB hBound

/-- For each smooth rank-three test, physical tensor curl is continuous
on the completed L² space of symmetric tangent tensors. -/
def curlAgainstSmooth (hn : 0 < n) {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) :
    smoothTensorLTwoSpace n →L[ℝ] ℝ :=
  (innerSL ℝ (exists_curlAgainstSmooth hn hF).choose).comp (smoothTensorLTwoSpace n).subtypeL

theorem curlAgainstSmooth_eq (hn : 0 < n) {F : Amb n → RankThree n}
    (hF : ContDiff ℝ ∞ F) (W : SmoothSymTangentTensorFields n) :
    curlAgainstSmooth hn hF (smoothTensorLTwo n W) = roundRankThreePair n F (roundCurlRankThree W.val) := by
  change ⟪(exists_curlAgainstSmooth hn hF).choose,smoothSymTangentToLp W⟫_ℝ = _
  rw [real_inner_comm]
  exact (exists_curlAgainstSmooth hn hF).choose_spec.2 W

theorem curlAgainstSmooth_bound (hn : 0 < n) {F : Amb n → RankThree n}
    (hF : ContDiff ℝ ∞ F) (W : smoothTensorLTwoSpace n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    |curlAgainstSmooth hn hF W| ≤ 3*rankThreeRoundH1 t F*‖W‖ := by
  let S : Set (smoothTensorLTwoSpace n) := {W | |curlAgainstSmooth hn hF W| ≤ 3*rankThreeRoundH1 t F*‖W‖}
  have hc : IsClosed S := isClosed_le (curlAgainstSmooth hn hF).continuous.abs (continuous_const.mul continuous_norm)
  have hR : Set.range (smoothTensorLTwo n) ⊆ S := by
    rintro _ ⟨V,rfl⟩
    change |curlAgainstSmooth hn hF (smoothTensorLTwo n V)| ≤ _
    rw [curlAgainstSmooth_eq hn hF V]
    exact curlTestOnTensor_bound hn hF V ht ht₁
  exact closure_minimal hR hc (smoothTensorLTwo_dense n W)

end YauGap.Geometry
