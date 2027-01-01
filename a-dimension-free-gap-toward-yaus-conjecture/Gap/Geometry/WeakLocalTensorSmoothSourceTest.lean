module

public import Gap.Geometry.WeakLocalTensorSourceTest
public import Gap.Geometry.LocalTensorScalarTest
public import Gap.Selection.PotentialCappedLimit

/-! # The physical source tests and the scalar Hessian test coincide on smooth charges -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Recovery YauGap.Moving
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ g : Amb n → ℝ} {A : Amb n → End n}

theorem vector_primitive_pair_symm (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l)
    {R V : Amb n → Amb n} (hR : ContDiff ℝ ∞ R) (hV : ContDiff ℝ ∞ V) :
    roundVectorPair n V (primitive hn l R) = roundVectorPair n R (primitive hn l V) := by
  have he (U Z : Amb n → Amb n) :
      roundVectorPair n U Z = roundRankThreePair n (embed n ∘ U) (embed n ∘ Z) := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => ((embed n).inner_map_map (U x) (Z x)).symm
  rw [he V,he R,← primitive_embed hn l R,← primitive_embed hn l V]
  exact rankThree_primitive_pair_symm hn hl ((embed n).toContinuousLinearMap.contDiff.comp hV)
    ((embed n).toContinuousLinearMap.contDiff.comp hR)

theorem smooth_normal_charge_tensor_eq (hn : 0 < n) (pair : SmoothPair ρ A)
    (hg : ContDiff ℝ ∞ g) (hG : VolumeHOne g (gradS g)) :
    weakNormalChargeTensor hn pair hG =
      smoothTensorLTwo n (smoothTensorScalarMul (pair.1.mul hg) (smoothComplementTensor hn pair)) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [weakNormalChargeTensor_ae hn pair hG,
    smoothSymTangentToLp_ae (smoothTensorScalarMul (pair.1.mul hg) (smoothComplementTensor hn pair))]
    with x hx hy
  change (weakNormalChargeTensor hn pair hG).val x =
      (smoothSymTangentToLp (smoothTensorScalarMul (pair.1.mul hg) (smoothComplementTensor hn pair))) x
  rw [hx,hy]
  rfl

set_option maxHeartbeats 1200000 in
theorem local_tensor_weakSources_smooth_eq (hn : 0 < n) (pair : SmoothPair ρ A)
    (hg : ContDiff ℝ ∞ g) {s l : ℝ} (hs : 0 < s) (hl : 0 < l) (W : SmoothSymTangentTensorFields n) :
    localTensorWeakSourcesPair hn l ρ g A (gradS g) W =
      ∫ x, (ρ x*g x)*localTensorScalarTest hn l A W x ∂round n := by
  let P := normalChargeTensor ρ A g
  let R := chargeGradientSource ρ A g
  let K := tensorCurvatureSource P
  let V := divTensor W.val
  let X := roundCurlRankThree W.val
  have hP := normalChargeTensor_smooth pair hg
  have hV := contDiff_divTensor (smoothSymTangent W).1
  have hX := roundCurlRankThree_contDiff (smoothSymTangent W).1
  have hR : ContDiff ℝ ∞ R := chargeCurrent_smooth pair hg
  have hK := tensorCurvatureSource_smooth hP
  have hXC := rankThreeHeatPrimitiveSingle_contDiff hn hl.le hX
  let F : SmoothRankThreeFields n := ⟨localCurlTestTime hn l W,hXC⟩
  have hG := volumeHOne_of_smooth hg
  have hCurl := (weak_normal_charge_tensor_exists hn pair hG).choose_spec.2 F
  change curlAgainstSmooth hn (smoothRankThree F) (weakNormalChargeTensor hn pair hG) =
    ∫ x, normalTensorSobolevPair ρ g A (gradS g) F.val x ∂round n at hCurl
  rw [smooth_normal_charge_tensor_eq hn pair hg hG,curlAgainstSmooth_eq] at hCurl
  have hC : (∫ x, normalTensorSobolevPair ρ g A (gradS g) (localCurlTestTime hn l W) x ∂round n) =
      roundRankThreePair n (localCurlPrimitive hn l P) (roundCurlRankThree W.val) := by
    rw [← hCurl]
    change roundRankThreePair n (rankThreeHeatPrimitiveSingle hn l X) (roundCurlRankThree P) = _
    rw [roundRankThreePair_comm]
    exact ((rankThree_primitive_pair_symm hn hl.le hX (roundCurlRankThree_contDiff hP)).symm).trans (roundRankThreePair_comm _ _)
  have hR' : (∫ x, ⟪A x (gradS g x),localCurrentTestTime hn l W x⟫_ℝ ∂weighted ρ) =
      roundVectorPair n (localCurrentPrimitive hn l R) V := by
    rw [weighted_integral_eq_mul pair]
    have heq : (∫ x, ρ x*⟪A x (gradS g x),primitive hn l V x⟫_ℝ ∂round n) =
        roundVectorPair n R (primitive hn l V) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change _ = ⟪ρ x • A x (gradS g x),primitive hn l V x⟫_ℝ
        rw [real_inner_smul_left]
    change (∫ x, ρ x*⟪A x (gradS g x),primitive hn l V x⟫_ℝ ∂round n) = _
    rw [heq]
    exact ((vector_primitive_pair_symm hn hl.le hR hV).symm).trans (roundVectorPair_comm _ _)
  have hK' : (∫ x, g x*curvatureLine A (localCurvatureTestTime hn l W) x ∂weighted ρ) =
      roundTensorPair n (localCurvaturePrimitive hn l P) W.val := by
    rw [← curvatureLine_roundPair hn pair]
    change roundTensorPair n K (tensorHeatPrimitive hn l W.val) = _
    exact (tensor_primitive_pair_symm hn hl.le hK (smoothSymTangent W).1).trans
      (roundTensorPair_comm _ _)
  rw [localTensorWeakSourcesPair,hC,hR',hK',← smooth_local_tensor_scalar_test hn pair hg hs hl W]
  exact (localHeatCorrectedTensor_primitive_pairing hn pair hg hs hl W.val
    (smoothSymTangent W).1 (smoothSymTangent W).2.1 (smoothSymTangent W).2.2).symm

end YauGap.Geometry
