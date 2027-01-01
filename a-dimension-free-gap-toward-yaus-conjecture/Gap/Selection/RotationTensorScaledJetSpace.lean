module

public import Gap.Selection.RotationTensorSmoothFields
public import Gap.Selection.RotationTensorSummedH1Jet
public import Gap.Selection.DenseHilbertDual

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
