module
public import GapChallenge.Shards.Part09
public import Gap.Selection.RotationTensorSmoothFields
public import Gap.Selection.DenseJetOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Gap.Selection.MovingHeatSourceMask
public import Gap.Selection.DenseJetOperatorTo
public import Gap.Selection.SeparableHilbertWeak
public import Gap.Geometry.RoundHeatGradient


/- Original independently audited shadow block: GapChallenge.Geometry.WeakCurlAdjoint -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def curlTestJetLpLinear (n : ℕ) :
    SmoothSymTangentTensorFields n →ₗ[ℝ] Lp (RankThreeValueJet n) 2 (round n) where
  toFun := curlTestJetLp
  map_add' U W := by
    apply Lp.ext
    filter_upwards [curlTestJetLp_ae U,curlTestJetLp_ae W,curlTestJetLp_ae (U+W),
      Lp.coeFn_add (curlTestJetLp U) (curlTestJetLp W)] with x hu hw ha ha'
    change (curlTestJetLp (U+W)) x = ((curlTestJetLp U)+(curlTestJetLp W)) x
    rw [ha,ha']
    change _ = (curlTestJetLp U) x+(curlTestJetLp W) x
    rw [hu,hw]
    change WithLp.toLp 2 (roundCurlRankThree (U.val+W.val) x,(0 : RankThreeLieJetSpace n)) = _
    rw [roundCurlRankThree_add_fields (smoothSymTangent U).1 (smoothSymTangent W).1]
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (by simp [curlTestJetField])
  map_smul' a U := by
    apply Lp.ext
    filter_upwards [curlTestJetLp_ae U,curlTestJetLp_ae (a • U),
      Lp.coeFn_smul a (curlTestJetLp U)] with x hu ha ha'
    change (curlTestJetLp (a • U)) x = (a • curlTestJetLp U) x
    rw [ha,ha']
    change _ = a • (curlTestJetLp U) x
    rw [hu]
    change WithLp.toLp 2 (roundCurlRankThree (a • U.val) x,(0 : RankThreeLieJetSpace n)) = _
    rw [roundCurlRankThree_smul_field]
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (by simp [curlTestJetField])

def rankThreeWeakCurlPairLinear (J : Lp (RankThreeValueJet n) 2 (round n)) :
    SmoothSymTangentTensorFields n →ₗ[ℝ] ℝ :=
  ((innerSL ℝ J).toLinearMap).comp (curlTestJetLpLinear n)

set_option maxHeartbeats 650000 in
theorem exists_rankThreeWeakCurlAdjoint (hn : 0 < n) (J : rankThreeRoundH1JetClosure n) :
    ∃ Z : smoothTensorLTwoSpace n, ‖Z‖ ≤ 3*‖J‖ ∧
      ∀ W, ⟪Z,smoothTensorLTwo n W⟫_ℝ = ⟪(J : Lp (RankThreeValueJet n) 2 (round n)),curlTestJetLp W⟫_ℝ := by
  let : CompleteSpace (smoothTensorLTwoSpace n) := (smoothTensorLTwoSpace_closed n).completeSpace_coe
  obtain ⟨Z,hZ,hEq⟩ := exists_hilbert_test_of_linear_bound (D := SmoothSymTangentTensorFields n)
    (H := smoothTensorLTwoSpace n) (smoothTensorLTwo n)
    (rankThreeWeakCurlPairLinear (n := n) J.val) (by positivity : 0 ≤ 3*‖J‖)
    (fun W => rankThreeWeakCurlPair_bound hn J.val J.property W)
  exact ⟨Z,hZ,fun W => (real_inner_comm _ _).trans (hEq W)⟩

def rankThreeWeakCurlAdjoint (hn : 0 < n) (J : rankThreeRoundH1JetClosure n) : smoothTensorLTwoSpace n :=
  (exists_rankThreeWeakCurlAdjoint hn J).choose

theorem rankThreeWeakCurlAdjoint_bound (hn : 0 < n) (J : rankThreeRoundH1JetClosure n) :
    ‖rankThreeWeakCurlAdjoint hn J‖ ≤ 3*‖J‖ :=
  (exists_rankThreeWeakCurlAdjoint hn J).choose_spec.1

theorem rankThreeWeakCurlAdjoint_pair (hn : 0 < n) (J : rankThreeRoundH1JetClosure n)
    (W : SmoothSymTangentTensorFields n) :
    ⟪rankThreeWeakCurlAdjoint hn J,smoothTensorLTwo n W⟫_ℝ =
      ⟪(J : Lp (RankThreeValueJet n) 2 (round n)),curlTestJetLp W⟫_ℝ :=
  (exists_rankThreeWeakCurlAdjoint hn J).choose_spec.2 W

theorem smoothTensorLTwo_ext_inner {U V : smoothTensorLTwoSpace n}
    (hEq : ∀ W, ⟪U,smoothTensorLTwo n W⟫_ℝ = ⟪V,smoothTensorLTwo n W⟫_ℝ) : U = V := by
  apply ext_inner_right ℝ
  intro Z
  have hClosed : IsClosed {W : smoothTensorLTwoSpace n | ⟪U,W⟫_ℝ = ⟪V,W⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  exact closure_minimal (Set.range_subset_iff.mpr hEq) hClosed ((smoothTensorLTwo_dense n) Z)

def rankThreeWeakCurlAdjointLinear (hn : 0 < n) :
    rankThreeRoundH1JetClosure n →ₗ[ℝ] smoothTensorLTwoSpace n where
  toFun := rankThreeWeakCurlAdjoint hn
  map_add' U V := by
    apply smoothTensorLTwo_ext_inner
    intro W
    rw [rankThreeWeakCurlAdjoint_pair,inner_add_left,rankThreeWeakCurlAdjoint_pair,rankThreeWeakCurlAdjoint_pair]
    exact inner_add_left _ _ _
  map_smul' a U := by
    apply smoothTensorLTwo_ext_inner
    intro W
    rw [rankThreeWeakCurlAdjoint_pair,real_inner_smul_left,rankThreeWeakCurlAdjoint_pair]
    exact real_inner_smul_left _ _ _

def rankThreeWeakCurlAdjointCLM (hn : 0 < n) :
    rankThreeRoundH1JetClosure n →L[ℝ] smoothTensorLTwoSpace n :=
  (rankThreeWeakCurlAdjointLinear hn).mkContinuous 3 (rankThreeWeakCurlAdjoint_bound hn)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorSummedH1Jet -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

/-- The (L^2) closure of actual smooth value and Lie-derivative jets at
scale one, used for the weak sum. -/
def tensorRoundH1JetClosure (n : ℕ) : Submodule ℝ (Lp (TensorValueJet n) 2 (round n)) :=
  (Submodule.span ℝ (Set.range (fun U : {f : Amb n → End n // ContDiff ℝ ∞ f} =>
    let Z := tensorScaledCutJet 1 (fun _ => 1) U.val
    (memLp_roundSupport (round_support n)
      (tensorScaledCutJet_continuous 1 continuous_const U.property)).toLp Z))).topologicalClosure

theorem tensorRoundH1JetClosure_mem {U : Amb n → End n} (hU : ContDiff ℝ ∞ U) :
    let Z := tensorScaledCutJet 1 (fun _ => 1) U
    (memLp_roundSupport (round_support n)
      (tensorScaledCutJet_continuous 1 continuous_const hU)).toLp Z ∈ tensorRoundH1JetClosure n := by
  intro Z
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨U,hU⟩,rfl⟩

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.WeakCorrectedTensorGraph -/
section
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

def localSymProjection (n : ℕ) :
    Lp (TensorCoordinates n) 2 (round n) →L[ℝ] Lp (TensorCoordinates n) 2 (round n) := by
  let : CompleteSpace (smoothTensorLTwoSpace n) := (smoothTensorLTwoSpace_closed n).completeSpace_coe
  exact (smoothTensorLTwoSpace n).starProjection

/-- A tensor with the three source terms of (M.17), interpreted via
the actual covariant derivative and the bounded volume curl adjoint. -/
def weakLocalCorrectedTensor (hn : 0 < n) (J₁ : LocalCurrentJetLp n)
    (J₂ : LocalCurvatureJetLp n) (J₃ : rankThreeRoundH1JetClosure n) :
    Lp (TensorCoordinates n) 2 (round n) :=
  localSymProjection n ((1/2 : ℝ) • (rankThreeWeakCurlAdjointCLM hn J₃).val +
    localCurrentDerivativeLp n J₁ + localCurvatureValueLp n J₂)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.WeakLocalTensorCompatibility -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def localCurrentJetOfSmooth {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) : LocalCurrentJetLp n :=
  (memLp_roundSupport (round_support n) (RankOne.valueJet_cont hY)).toLp (RankOne.valueJet Y)

def localCurvatureJetOfSmooth {Y : Amb n → End n} (hY : ContDiff ℝ ∞ Y) : LocalCurvatureJetLp n :=
  (memLp_roundSupport (round_support n)
    (tensorScaledCutJet_continuous 1 continuous_const hY)).toLp (tensorScaledCutJet 1 (fun _ => 1) Y)

def localCurlJetOfSmooth {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) : rankThreeRoundH1JetClosure n :=
  ⟨rankThreeFullJetLp ⟨Y,hY⟩,rankThreeRoundH1JetClosure_mem hY⟩

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorScaledJetSpace -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery


variable {n : ℕ}

local notation "tc" => Geometry.tensorCoordinates


def tensorScaledFullJet (t : ℝ) (V : Amb n → End n) : Amb n → TensorValueJet n :=
  tensorScaledCutJet t (fun _ => 1) V

theorem tensorScaledFullJet_add (t : ℝ) {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    tensorScaledFullJet t (V+W) x = tensorScaledFullJet t V x+tensorScaledFullJet t W x := by
  have hJ : rotationTensorJet (V+W) x = rotationTensorJet V x+rotationTensorJet W x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • tc (tensorLieDerivative (coordinateKilling p) (V+W) x) = _
    rw [tensorLieDerivative_add_fields _ hV hW,map_add,smul_add]
    rfl
  unfold tensorScaledFullJet tensorScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • tc (V x+W x),(1 : ℝ) • (rotationTensorJet V x+rotationTensorJet W x)) =
    (((Real.sqrt t⁻¹ * 1) • tc (V x) + (Real.sqrt t⁻¹ * 1) • tc (W x)),
      (1 : ℝ) • rotationTensorJet V x + (1 : ℝ) • rotationTensorJet W x)
  simp only [map_add,smul_add]

theorem tensorScaledFullJet_smul (t a : ℝ) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    tensorScaledFullJet t (a • V) x = a • tensorScaledFullJet t V x := by
  have hJ : rotationTensorJet (a • V) x = a • rotationTensorJet V x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • tc (tensorLieDerivative (coordinateKilling p) (a • V) x) = _
    rw [tensorLieDerivative_smul_field a _ hV,map_smul]
    exact smul_comm _ _ _
  unfold tensorScaledFullJet tensorScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • tc (a • V x),(1 : ℝ) • (a • rotationTensorJet V x)) =
    (a • ((Real.sqrt t⁻¹ * 1) • tc (V x)),a • ((1 : ℝ) • rotationTensorJet V x))
  rw [map_smul,smul_comm (Real.sqrt t⁻¹ * 1) a,smul_comm (1 : ℝ) a]

theorem tensorScaledFullJet_memLp (t : ℝ) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    MemLp (tensorScaledFullJet t V) 2 (round n) :=
  memLp_roundSupport (round_support n) (tensorScaledCutJet_continuous t continuous_const hV)

def tensorScaledFullJetLp (t : ℝ) (V : SmoothTensorFields n) :
    Lp (WithLp 2 (TensorCoordinates n × TensorLieJet n)) 2 (round n) :=
  (tensorScaledFullJet_memLp t (smoothTensor V)).toLp (tensorScaledFullJet t V)

theorem tensorScaledFullJetLp_ae (t : ℝ) (V : SmoothTensorFields n) :
    tensorScaledFullJetLp t V =ᵐ[round n] tensorScaledFullJet t V :=
  MemLp.coeFn_toLp _

def tensorScaledFullJetLpLinear (n : ℕ) (t : ℝ) :
    SmoothTensorFields n →ₗ[ℝ] Lp (WithLp 2 (TensorCoordinates n × TensorLieJet n)) 2 (round n) where
  toFun := tensorScaledFullJetLp t
  map_add' := by
    intro U V
    apply Lp.ext
    filter_upwards [tensorScaledFullJetLp_ae t U,tensorScaledFullJetLp_ae t V,tensorScaledFullJetLp_ae t (U+V),
      Lp.coeFn_add (tensorScaledFullJetLp t U) (tensorScaledFullJetLp t V)] with x hu hv hUV hs
    change tensorScaledFullJetLp t (U+V) x = (tensorScaledFullJetLp t U+tensorScaledFullJetLp t V) x
    rw [hUV,hs]
    change tensorScaledFullJet t (U.val+V.val) x =
      tensorScaledFullJetLp t U x+tensorScaledFullJetLp t V x
    rw [tensorScaledFullJet_add t (smoothTensor U) (smoothTensor V),hu,hv]
  map_smul' := by
    intro a U
    apply Lp.ext
    filter_upwards [tensorScaledFullJetLp_ae t U,tensorScaledFullJetLp_ae t (a • U),
      Lp.coeFn_smul a (tensorScaledFullJetLp t U)] with x hu hAu hs
    change tensorScaledFullJetLp t (a • U) x = (a • tensorScaledFullJetLp t U) x
    rw [hAu,hs]
    change tensorScaledFullJet t (a • (↑U : Amb n → End n)) x = a • tensorScaledFullJetLp t U x
    rw [tensorScaledFullJet_smul t a (smoothTensor U),hu]

def tensorSobolevSpace (n : ℕ) (t : ℝ) : Submodule ℝ (Lp (TensorValueJet n) 2 (round n)) :=
  (tensorScaledFullJetLpLinear n t).range.topologicalClosure

instance tensorSobolevSpace_complete (n : ℕ) (t : ℝ) : CompleteSpace (tensorSobolevSpace n t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def tensorSobolevJet (n : ℕ) (t : ℝ) :
    SmoothTensorFields n →ₗ[ℝ] tensorSobolevSpace n t :=
  (tensorScaledFullJetLpLinear n t).codRestrict _ (fun V =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ V))

theorem tensorSobolevJet_dense (n : ℕ) (t : ℝ) : DenseRange (tensorSobolevJet n t) := by
  intro x
  rw [closure_subtype]
  have hr : Subtype.val '' Set.range (tensorSobolevJet n t) =
      Set.range (tensorScaledFullJetLpLinear n t) := by
    rw [← Set.range_comp]
    rfl
  rw [hr]
  exact x.property

theorem tensorSobolevJet_norm {t : ℝ} (ht : 0 ≤ t) (V : SmoothTensorFields n) :
    ‖tensorSobolevJet n t V‖ = tensorRoundH1 t V.val := by
  change ‖tensorScaledFullJetLp t V‖ = _
  rw [← Real.sqrt_sq (norm_nonneg (tensorScaledFullJetLp t V)),hilbert_Lp_normSq]
  have he : (fun x => ‖tensorScaledFullJetLp t V x‖^2) =ᵐ[round n]
      (fun x => ‖tensorScaledFullJet t V x‖^2) :=
    (tensorScaledFullJetLp_ae t V).mono (fun _ hx => congrArg (fun z : TensorValueJet n => ‖z‖^2) hx)
  rw [integral_congr_ae he]
  have hj (x : Amb n) :
      ‖tensorScaledFullJet t V x‖^2 = ‖rotationTensorJet V x‖^2+t⁻¹*hsSq (V.val x) := by
    unfold tensorScaledFullJet
    rw [tensorScaledCutJet_normSq ht,one_pow,one_mul,hsSq]
  simp_rw [hj]
  have hJ : Integrable (fun x => ‖rotationTensorJet V.val x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((rotationTensorJet_continuous (smoothTensor V)).norm.pow 2)
  have hV : Integrable (fun x => hsSq (V.val x)) (round n) :=
    (Smoothing.round_param n).integrable ((Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp (smoothTensor V).continuous).norm.pow 2)
  rw [integral_add hJ (hV.const_mul _),integral_const_mul]
  rfl

theorem tensorSobolevJet_inner {t : ℝ} (_ht : 0 ≤ t) (U V : SmoothTensorFields n) :
    ⟪tensorSobolevJet n t U,tensorSobolevJet n t V⟫_ℝ =
      ∫ x,⟪tensorScaledFullJet t U x,tensorScaledFullJet t V x⟫_ℝ ∂round n := by
  change ⟪tensorScaledFullJetLp t U,tensorScaledFullJetLp t V⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tensorScaledFullJetLp_ae t U,tensorScaledFullJetLp_ae t V] with x hU hV
  change ⟪tensorScaledFullJetLp t U x,tensorScaledFullJetLp t V x⟫_ℝ = _
  rw [hU,hV]

theorem tensorSobolevJet_as_load (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U V : SmoothTensorFields n) :
    ⟪tensorSobolevJet n t U,tensorSobolevJet n t V⟫_ℝ =
      roundTensorPair n (tensorJetTest t (fun _ => 1) U.val) V.val := by
  rw [tensorSobolevJet_inner ht,tensorJetTest_pair_cutJet hn ht contDiff_const (smoothTensor U) (smoothTensor V)]
  rfl

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorHeatDistribution -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def tensorShiftLoad (t : ℝ) (U : SmoothTensorFields n) : SmoothTensorFields n :=
  ⟨tensorJetTest t (fun _ => 1) U.val,tensorJetTest_smooth t contDiff_const (smoothTensor U)⟩

theorem tensorShiftLoad_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U : SmoothTensorFields n) :
    TensorDualBound t (tensorShiftLoad t U).val ‖tensorSobolevJet n t U‖ := by
  intro V hV
  let W : SmoothTensorFields n := ⟨V,hV⟩
  change |roundTensorPair n (tensorJetTest t (fun _ => 1) U.val) W.val| ≤
    ‖tensorSobolevJet n t U‖ * tensorRoundH1 t W.val
  rw [← tensorSobolevJet_as_load hn ht U W,← tensorSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem tensor_primitive_pair_symm (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → End n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    roundTensorPair n F (tensorHeatPrimitive hn L G) =
      roundTensorPair n G (tensorHeatPrimitive hn L F) := by
  rw [tensorPrimitive_pair_integral hn hL hF.continuous hG,
    tensorPrimitive_pair_integral hn hL hG.continuous hF]
  apply intervalIntegral.integral_congr
  intro l _
  change roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G) =
    roundTensorPair n G (tensorRotationHeat hn (Real.toNNReal l) F)
  exact (roundTensorPair_heat_selfAdjoint_all hn _ hF.continuous hG.continuous).trans (roundTensorPair_comm _ _)

set_option maxHeartbeats 900000 in
theorem tensor_primitive_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ∃ K : tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n t,
      ‖K‖ ≤ 2+L/t ∧ ∀ U : SmoothTensorFields n,
      K (tensorSobolevJet n t U) = tensorSobolevJet n t
        ⟨tensorHeatPrimitive hn L (tensorShiftLoad t U).val,
          tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t U))⟩ := by
  let J := tensorSobolevJet n t
  let P (U : SmoothTensorFields n) : SmoothTensorFields n :=
    ⟨tensorHeatPrimitive hn L (tensorShiftLoad t U).val,
      tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t U))⟩
  let C : ℝ := 2+L/t
  have hC : 0 ≤ C := add_nonneg (by norm_num) (div_nonneg hL ht.le)
  have hExt := @dense_symmetric_jet_operator_extension (↥(SmoothTensorFields n)) (↥(tensorSobolevSpace n t))
    (inferInstanceAs (AddCommGroup (SmoothTensorFields n)))
    (inferInstanceAs (Module ℝ (SmoothTensorFields n)))
    (inferInstanceAs (NormedAddCommGroup (tensorSobolevSpace n t)))
    (inferInstanceAs (InnerProductSpace ℝ (tensorSobolevSpace n t)))
    (tensorSobolevSpace_complete n t)
  have hJD : DenseRange J := tensorSobolevJet_dense n t
  refine hExt J hJD (fun U => J (P U)) hC ?_ ?_
  · intro U
    rw [tensorSobolevJet_norm ht.le (P U)]
    exact tensorHeatPrimitive_dual_to_H1 hn (smoothTensor (tensorShiftLoad t U)) hL ht
      (norm_nonneg _) (tensorShiftLoad_dual hn ht.le U)
  · intro U V
    change ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ
    rw [real_inner_comm (J V) (J (P U)),tensorSobolevJet_as_load hn ht.le V (P U),
      tensorSobolevJet_as_load hn ht.le U (P V)]
    exact tensor_primitive_pair_symm hn hL (smoothTensor (tensorShiftLoad t V))
      (smoothTensor (tensorShiftLoad t U))

/-- Actual primitive of the physical heat acting on the Sobolev-dual
distribution represented by a Riesz vector at scale `t`. -/
def tensorDistributionPrimitive (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n t :=
  (tensor_primitive_distribution_exists hn ht hL).choose

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorSupportedDistribution -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def TensorDistributionSupported {t : ℝ} (Y : tensorSobolevSpace n t) (S : Set (Amb n)) : Prop :=
  ∀ V : SmoothTensorFields n, (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) →
    ⟪Y,tensorSobolevJet n t V⟫_ℝ = 0

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorDistributionRescale -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem tensorRescaleJet_smooth {t : ℝ} (ht : 0 < t) (U : SmoothTensorFields n) :
    scaleFirstSquare (Real.sqrt t) (tensorScaledFullJetLp t U) = tensorScaledFullJetLp 1 U := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t) (tensorScaledFullJetLp t U),
      tensorScaledFullJetLp_ae t U,tensorScaledFullJetLp_ae 1 U] with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t) (tensorScaledFullJetLp t U) x = _
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold tensorScaledFullJet tensorScaledCutJet
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t • ((Real.sqrt t⁻¹ * 1) • Geometry.tensorCoordinates (U.val x)), (1:ℝ) • rotationTensorJet U x) =
    ((Real.sqrt (1:ℝ)⁻¹*1) • Geometry.tensorCoordinates (U.val x),(1:ℝ) • rotationTensorJet U x)
  rw [smul_smul,mul_one,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,inv_one,mul_one]
  rw [Real.sqrt_one]

set_option maxHeartbeats 800000 in
theorem tensorRescaleJet_mem {t : ℝ} (ht : 0 < t) (U : tensorSobolevSpace n t) :
    scaleFirstSquare (Real.sqrt t) U.val ∈ tensorRoundH1JetClosure n := by
  let K := tensorRoundH1JetClosure n
  have hClosed : IsClosed {x : tensorSobolevSpace n t | scaleFirstSquare (Real.sqrt t) x.val ∈ K} :=
    (Submodule.isClosed_topologicalClosure _).preimage
      ((scaleFirstSquare (H := TensorCoordinates n) (E := TensorLieJet n) (μ := round n) (Real.sqrt t)).continuous.comp
        continuous_subtypeVal)
  exact (tensorSobolevJet_dense n t).induction_on U hClosed (fun V => by
    change scaleFirstSquare (Real.sqrt t) (tensorScaledFullJetLp t V) ∈ K
    rw [tensorRescaleJet_smooth ht]
    exact tensorRoundH1JetClosure_mem (smoothTensor V))

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.TensorJetRescale -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace Metric
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

open YauGap.Selection

variable {n : ℕ}

theorem tensorRoundH1JetClosure_eq (n : ℕ) :
    tensorRoundH1JetClosure n = tensorSobolevSpace n 1 := by
  unfold tensorRoundH1JetClosure tensorSobolevSpace
  congr 1
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨U,rfl⟩
    exact ⟨⟨U.val,U.property⟩,rfl⟩
  · rintro _ ⟨U,rfl⟩
    exact Submodule.subset_span ⟨⟨U.val,U.property⟩,rfl⟩

def tensorRescale (n : ℕ) {t : ℝ} (ht : 0 < t) :
    tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n 1 :=
  ((scaleFirstSquare (Real.sqrt t)).comp (tensorSobolevSpace n t).subtypeL).codRestrict _
    (fun U => (tensorRoundH1JetClosure_eq n) ▸ tensorRescaleJet_mem ht U)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.LocalScalarPrimitiveMeasurable -/
section
@[expose] public noncomputable section

open MeasureTheory InnerProductSpace YauGap.Recovery YauGap.Selection
open scoped ContDiff InnerProductSpace Interval
namespace YauGap.Geometry

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

def scalarRotationPrimitive (hn : 0 < n) (L : ℝ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ r in 0..L, scalarRotationHeat hn r.toNNReal f x

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.LocalTensorScalarTest -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Recovery YauGap.Heat
open scoped Topology ContDiff InnerProductSpace Interval ENNReal
namespace YauGap.Geometry

variable {n : ℕ}


def localTensorScalarTest (hn : 0 < n) (t : ℝ) (A : Amb n → End n)
    (W : SmoothSymTangentTensorFields n) (x : Amb n) : ℝ :=
  scalarRotationPrimitive hn t (divS (divTensor W.val)) x +
  ⟪tensorCoordinates (complement A x),tensorCoordinates (W.val x-tensorRotationHeat hn t.toNNReal W.val x)⟫_ℝ

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.WeakLocalTensorTrace -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def tensorVolumeTrace (n : ℕ) : Lp (TensorCoordinates n) 2 (round n) →L[ℝ] Lp ℝ 2 (round n) :=
  (innerSL ℝ (tensorCoordinates (1 : End n))).compLpL 2 (round n)

end YauGap.Geometry

end
end
