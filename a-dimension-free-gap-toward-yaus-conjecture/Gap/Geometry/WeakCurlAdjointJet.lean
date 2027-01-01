module

public import Gap.Geometry.CurlJetFunctional
public import Gap.Angular.WeakRoundCurl
public import Gap.Selection.RankThreeSummedH1Jet

/-! # The curl adjoint on the closed actual rank-three first-jet graph -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def curlTestJetField (W : SmoothSymTangentTensorFields n) (x : Amb n) : RankThreeValueJet n :=
  WithLp.toLp 2 (roundCurlRankThree W.val x,0)

theorem curlTestJetField_continuous (W : SmoothSymTangentTensorFields n) :
    Continuous (curlTestJetField W) :=
  (WithLp.prod_continuous_toLp 2 (RankThree n) (RankThreeLieJetSpace n)).comp
    ((roundCurlRankThree_contDiff (smoothSymTangent W).1).continuous.prodMk continuous_const)

def curlTestJetLp (W : SmoothSymTangentTensorFields n) : Lp (RankThreeValueJet n) 2 (round n) :=
  (memLp_roundSupport (round_support n) (curlTestJetField_continuous W)).toLp (curlTestJetField W)

theorem curlTestJetLp_ae (W : SmoothSymTangentTensorFields n) :
    curlTestJetLp W =ᵐ[round n] curlTestJetField W := MemLp.coeFn_toLp _

theorem rankThreeFullJet_curlPair (F : SmoothRankThreeFields n) (W : SmoothSymTangentTensorFields n) :
    ⟪rankThreeFullJetLp F,curlTestJetLp W⟫_ℝ =
    roundRankThreePair n F.val (roundCurlRankThree W.val) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rankThreeFullJetLp_ae F,curlTestJetLp_ae W] with x f g
  rw [f,g,curlTestJetField,rankThreeFullJet,rankThreeScaledCutJet,WithLp.prod_inner_apply]
  change ⟪(Real.sqrt (1:ℝ)⁻¹ * 1) • F.val x,roundCurlRankThree W.val x⟫_ℝ +
    ⟪_,(0 : RankThreeLieJetSpace n)⟫_ℝ = _
  simp

theorem rankThreeRoundH1JetClosure_eq (n : ℕ) :
    (rankThreeRoundH1JetClosure n : Set (Lp (RankThreeValueJet n) 2 (round n))) =
      closure (Set.range (rankThreeFullJetLpLinear n)) := by
  change closure (↑(Submodule.span ℝ (Set.range (rankThreeFullJetLpLinear n))) :
    Set (Lp (RankThreeValueJet n) 2 (round n))) = _
  rw [← LinearMap.coe_range,Submodule.span_eq]

theorem rankThreeWeakCurlPair_bound (hn : 0 < n) (J : Lp (RankThreeValueJet n) 2 (round n))
    (hJ : J ∈ rankThreeRoundH1JetClosure n) (W : SmoothSymTangentTensorFields n) :
    |⟪J,curlTestJetLp W⟫_ℝ| ≤ 3*‖J‖*‖smoothSymTangentToLp W‖ := by
  obtain ⟨W₀,hW₀,hEq⟩ := round_curl_fixed_valueJet_test hn (smoothSymTangent W).1
    (smoothSymTangent W).2.1 (smoothSymTangent W).2.2
  have hSame (F : SmoothRankThreeFields n) :
      ⟪rankThreeFullJetLp F,curlTestJetLp W⟫_ℝ = ⟪rankThreeFullJetLp F,W₀⟫_ℝ := by
    rw [rankThreeFullJet_curlPair,L2.inner_def]
    refine (hEq F.val (smoothRankThree F)).symm.trans (integral_congr_ae ?_)
    filter_upwards [rankThreeFullJetLp_ae F] with x hx
    rw [hx]
  have hClosed : IsClosed {F : Lp (RankThreeValueJet n) 2 (round n) |
      ⟪F,curlTestJetLp W⟫_ℝ = ⟪F,W₀⟫_ℝ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hJJ : ⟪J,curlTestJetLp W⟫_ℝ = ⟪J,W₀⟫_ℝ := by
    have h := closure_minimal (Set.range_subset_iff.mpr hSame) hClosed
    exact h ((rankThreeRoundH1JetClosure_eq n) ▸ hJ)
  have hNW : Real.sqrt (∫ x, hsSq (W.val x) ∂round n) = ‖smoothSymTangentToLp W‖ := by
    rw [← smoothSymTangentToLp_normSq,Real.sqrt_sq (norm_nonneg _)]
  rw [hJJ]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hW₀.trans_eq (congrArg (fun a : ℝ => 3*a) hNW)) (norm_nonneg _)).trans_eq (by ring))

end YauGap.Geometry
