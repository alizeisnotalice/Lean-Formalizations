module

public import Gap.Selection.RankThreeScaledJetSpace
public import Gap.Selection.DenseJetOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def rankThreeSmoothMul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    SmoothRankThreeFields n →ₗ[ℝ] SmoothRankThreeFields n where
  toFun U := ⟨fun x => χ x • U.val x,hχ.smul (smoothRankThree U)⟩
  map_add' U V := Subtype.ext (funext fun x => smul_add (χ x) (U.val x) (V.val x))
  map_smul' a V := Subtype.ext (funext fun x => smul_comm (χ x) a (V.val x))

theorem rankThreeJet_scalar_mul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeJet (fun y => χ y • V y) x =
      χ x • rankThreeJet V x+rankThreeWeightJet χ (V x) x := by
  ext p : 1
  let K := coordinateKilling p
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change c • rankThreeLieDerivative K (fun y => χ y • V y) x =
    χ x • (c • rankThreeLieDerivative K V x)+(c*fderiv ℝ χ x (K x)) • V x
  rw [rankThreeLieDerivative_scalar_mul K hχ hV,smul_add,smul_comm c (χ x),smul_smul,add_comm]

theorem rankThreeScaledJet_scalar_mul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (t : ℝ) (x : Amb n) :
    rankThreeScaledFullJet t (fun y => χ y • V y) x =
      χ x • rankThreeScaledFullJet t V x + WithLp.toLp 2 (0,rankThreeWeightJet χ (V x) x) := by
  unfold rankThreeScaledFullJet rankThreeScaledCutJet
  rw [rankThreeJet_scalar_mul hχ hV]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • (χ x • V x),(1 : ℝ) •
      (χ x • rankThreeJet V x+rankThreeWeightJet χ (V x) x)) =
    (χ x • ((Real.sqrt t⁻¹ * 1) • V x)+0,χ x • ((1 : ℝ) • rankThreeJet V x)+rankThreeWeightJet χ (V x) x)
  rw [smul_comm (Real.sqrt t⁻¹ * 1) (χ x)]
  simp only [one_smul,add_zero]

theorem rankThreeScaledJet_value_le {t : ℝ} (ht : 0 < t) (V : Amb n → RankThree n) (x : Amb n) :
    ‖V x‖ ≤ Real.sqrt t * ‖rankThreeScaledFullJet t V x‖ := by
  have h : ‖rankThreeScaledFullJet t V x‖^2 =
      ‖rankThreeJet V x‖^2+t⁻¹*‖V x‖^2 := by
    unfold rankThreeScaledFullJet
    rw [rankThreeScaledCutJet_normSq ht.le,one_pow,one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow,Real.sq_sqrt ht.le,h]
  calc
    _ = t * (t⁻¹ * ‖V x‖^2) := by rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    _ ≤ t * (‖rankThreeJet V x‖^2+t⁻¹*‖V x‖^2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) ht.le

theorem rankThreeSmoothMul_jet_bound (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {G : ℝ} (hG : 0 ≤ G)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχ₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G) (V : SmoothRankThreeFields n) :
    ‖rankThreeSobolevJet n t (rankThreeSmoothMul hχ V)‖ ≤
      (1+G*Real.sqrt t)*‖rankThreeSobolevJet n t V‖ := by
  let D := 1+G*Real.sqrt t
  have hD : 0 ≤ D := by unfold D; positivity
  have hv (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖rankThreeScaledFullJet t (rankThreeSmoothMul hχ V).val x‖ ≤ D*‖rankThreeScaledFullJet t V.val x‖ := by
    change ‖rankThreeScaledFullJet t (fun y => χ y • V.val y) x‖ ≤ _
    rw [rankThreeScaledJet_scalar_mul hχ (smoothRankThree V)]
    dsimp only [D]
    refine (norm_add_le _ _).trans ?_
    have he : ‖WithLp.toLp 2 ((0 : RankThree n),rankThreeWeightJet χ (V.val x) x)‖ =
        ‖rankThreeWeightJet χ (V.val x) x‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      change Real.sqrt (‖(0 : RankThree n)‖^2+‖rankThreeWeightJet χ (V.val x) x‖^2) = _
      rw [norm_zero,zero_pow two_ne_zero,zero_add,Real.sqrt_sq (norm_nonneg _)]
    rw [he,norm_smul,Real.norm_eq_abs,rankThreeWeightJet_norm hn χ (V.val x) hx,add_mul,one_mul]
    apply add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχ₀ x hx))
    exact ((mul_le_mul_of_nonneg_right (hχ₁ x hx) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (rankThreeScaledJet_value_le ht V.val x) hG)).trans_eq (by ring)
  let W := rankThreeSmoothMul hχ V
  change ‖rankThreeScaledFullJetLp t W‖ ≤ D*‖rankThreeScaledFullJetLp t V‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).1
  rw [mul_pow,hilbert_Lp_normSq,hilbert_Lp_normSq,← integral_const_mul]
  have hIW := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (rankThreeScaledFullJetLp t W))).1
    (Lp.memLp (rankThreeScaledFullJetLp t W))
  have hIV := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (rankThreeScaledFullJetLp t V))).1
    (Lp.memLp (rankThreeScaledFullJetLp t V))
  apply integral_mono_ae hIW (hIV.const_mul _)
  filter_upwards [rankThreeScaledFullJetLp_ae t W,rankThreeScaledFullJetLp_ae t V,round_support n]
    with x hW hV hx
  change ‖rankThreeScaledFullJetLp t W x‖^2 ≤ D^2*‖rankThreeScaledFullJetLp t V x‖^2
  rw [hW,hV,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hv x hx) 2

theorem rankThreeSmoothMul_extension (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) :
    ∃ P : rankThreeSobolevSpace n t →L[ℝ] rankThreeSobolevSpace n t, ∀ V,
      P (rankThreeSobolevJet n t V) = rankThreeSobolevJet n t (rankThreeSmoothMul hχ V) := by
  obtain ⟨G,hG⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (contDiff_gradS hχ).continuous.continuousOn
  let B := max 0 G
  have hB : 0 ≤ B := le_max_left _ _
  obtain ⟨P,_,hP⟩ := dense_jet_operator_extension (rankThreeSobolevJet n t) (rankThreeSobolevJet_dense n t)
    ((rankThreeSobolevJet n t).comp (rankThreeSmoothMul hχ)) (C := 1+B*Real.sqrt t) (by positivity)
    (rankThreeSmoothMul_jet_bound hn ht hχ hB hχ₀ (fun x hx =>
      (hG x ((mem_sphere_zero_iff_norm).mpr hx)).trans (le_max_right _ _)))
  exact ⟨P,hP⟩

end YauGap.Selection
