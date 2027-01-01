module

public import Gap.Paper.FixedRankScaledJetSpace
public import Gap.Selection.DenseJetOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankSmoothMul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    SmoothFixedRankFields n rank →ₗ[ℝ] SmoothFixedRankFields n rank where
  toFun U := ⟨fun x => χ x • U.val x,hχ.smul (smoothFixedRank U)⟩
  map_add' U V := Subtype.ext (funext fun x => smul_add (χ x) (U.val x) (V.val x))
  map_smul' a V := Subtype.ext (funext fun x => smul_comm (χ x) a (V.val x))

theorem fixedRankJet_scalar_mul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankJet (fun y => χ y • V y) x =
      χ x • fixedRankJet V x+fixedRankWeightJet χ (V x) x := by
  ext p : 1
  let K := coordinateKilling p
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change c • fixedRankLieDerivative K (fun y => χ y • V y) x =
    χ x • (c • fixedRankLieDerivative K V x)+(c*fderiv ℝ χ x (K x)) • V x
  rw [fixedRankLieDerivative_scalar_mul K hχ hV,smul_add,smul_comm c (χ x),smul_smul,add_comm]

theorem fixedRankScaledJet_scalar_mul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) (t : ℝ) (x : Amb n) :
    fixedRankScaledFullJet t (fun y => χ y • V y) x =
      χ x • fixedRankScaledFullJet t V x + WithLp.toLp 2 (0,fixedRankWeightJet χ (V x) x) := by
  unfold fixedRankScaledFullJet fixedRankScaledCutJet
  rw [fixedRankJet_scalar_mul hχ hV]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • (χ x • V x),(1 : ℝ) •
      (χ x • fixedRankJet V x+fixedRankWeightJet χ (V x) x)) =
    (χ x • ((Real.sqrt t⁻¹ * 1) • V x)+0,χ x • ((1 : ℝ) • fixedRankJet V x)+fixedRankWeightJet χ (V x) x)
  rw [smul_comm (Real.sqrt t⁻¹ * 1) (χ x)]
  simp only [one_smul,add_zero]

theorem fixedRankScaledJet_value_le {t : ℝ} (ht : 0 < t) (V : Amb n → FixedRank n rank) (x : Amb n) :
    ‖V x‖ ≤ Real.sqrt t * ‖fixedRankScaledFullJet t V x‖ := by
  have h : ‖fixedRankScaledFullJet t V x‖^2 =
      ‖fixedRankJet V x‖^2+t⁻¹*‖V x‖^2 := by
    unfold fixedRankScaledFullJet
    rw [fixedRankScaledCutJet_normSq ht.le,one_pow,one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow,Real.sq_sqrt ht.le,h]
  calc
    _ = t * (t⁻¹ * ‖V x‖^2) := by rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    _ ≤ t * (‖fixedRankJet V x‖^2+t⁻¹*‖V x‖^2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) ht.le

theorem fixedRankSmoothMul_jet_bound (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {G : ℝ} (hG : 0 ≤ G)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχ₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G) (V : SmoothFixedRankFields n rank) :
    ‖fixedRankSobolevJet n rank t (fixedRankSmoothMul hχ V)‖ ≤
      (1+G*Real.sqrt t)*‖fixedRankSobolevJet n rank t V‖ := by
  let D := 1+G*Real.sqrt t
  have hD : 0 ≤ D := by unfold D; positivity
  have hv (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖fixedRankScaledFullJet t (fixedRankSmoothMul hχ V).val x‖ ≤ D*‖fixedRankScaledFullJet t V.val x‖ := by
    change ‖fixedRankScaledFullJet t (fun y => χ y • V.val y) x‖ ≤ _
    rw [fixedRankScaledJet_scalar_mul hχ (smoothFixedRank V)]
    dsimp only [D]
    refine (norm_add_le _ _).trans ?_
    have he : ‖WithLp.toLp 2 ((0 : FixedRank n rank),fixedRankWeightJet χ (V.val x) x)‖ =
        ‖fixedRankWeightJet χ (V.val x) x‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      change Real.sqrt (‖(0 : FixedRank n rank)‖^2+‖fixedRankWeightJet χ (V.val x) x‖^2) = _
      rw [norm_zero,zero_pow two_ne_zero,zero_add,Real.sqrt_sq (norm_nonneg _)]
    rw [he,norm_smul,Real.norm_eq_abs,fixedRankWeightJet_norm hn χ (V.val x) hx,add_mul,one_mul]
    apply add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχ₀ x hx))
    exact ((mul_le_mul_of_nonneg_right (hχ₁ x hx) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (fixedRankScaledJet_value_le ht V.val x) hG)).trans_eq (by ring)
  let W := fixedRankSmoothMul hχ V
  change ‖fixedRankScaledFullJetLp t W‖ ≤ D*‖fixedRankScaledFullJetLp t V‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).1
  rw [mul_pow,hilbert_Lp_normSq,hilbert_Lp_normSq,← integral_const_mul]
  have hIW := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (fixedRankScaledFullJetLp t W))).1
    (Lp.memLp (fixedRankScaledFullJetLp t W))
  have hIV := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (fixedRankScaledFullJetLp t V))).1
    (Lp.memLp (fixedRankScaledFullJetLp t V))
  apply integral_mono_ae hIW (hIV.const_mul _)
  filter_upwards [fixedRankScaledFullJetLp_ae t W,fixedRankScaledFullJetLp_ae t V,round_support n]
    with x hW hV hx
  change ‖fixedRankScaledFullJetLp t W x‖^2 ≤ D^2*‖fixedRankScaledFullJetLp t V x‖^2
  rw [hW,hV,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hv x hx) 2

theorem fixedRankSmoothMul_extension (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) :
    ∃ P : fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank t, ∀ V,
      P (fixedRankSobolevJet n rank t V) = fixedRankSobolevJet n rank t (fixedRankSmoothMul hχ V) := by
  obtain ⟨G,hG⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (contDiff_gradS hχ).continuous.continuousOn
  let B := max 0 G
  have hB : 0 ≤ B := le_max_left _ _
  obtain ⟨P,_,hP⟩ := dense_jet_operator_extension (fixedRankSobolevJet n rank t) (fixedRankSobolevJet_dense n rank t)
    ((fixedRankSobolevJet n rank t).comp (fixedRankSmoothMul hχ)) (C := 1+B*Real.sqrt t) (by positivity)
    (fixedRankSmoothMul_jet_bound hn ht hχ hB hχ₀ (fun x hx =>
      (hG x ((mem_sphere_zero_iff_norm).mpr hx)).trans (le_max_right _ _)))
  exact ⟨P,hP⟩

end YauGap.Selection
