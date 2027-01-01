module

public import Gap.Angular.LocalWedgeEnergy
public import Gap.Angular.RankThreeMultiplierLength
public import Gap.Angular.AngularIntegrals

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

theorem continuous_wedgeRankThree : Continuous (fun p : Amb n × End n ↦ wedgeRankThree p.1 p.2) := by
  have hs : ContDiff ℝ ∞ (fun p : Amb n × End n ↦ wedgeRankThree p.1 p.2) := by
    apply contDiff_euclidean.mpr
    rintro ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change ContDiff ℝ ∞ (fun p : Amb n × End n ↦ wedgeTensor p.1 p.2 (e i) (e j) (e k))
    unfold wedgeTensor
    exact (((contDiff_fst.inner ℝ contDiff_const).mul
      (contDiff_const.inner ℝ (contDiff_snd.clm_apply contDiff_const))).sub
      ((contDiff_fst.inner ℝ contDiff_const).mul
        (contDiff_const.inner ℝ (contDiff_snd.clm_apply contDiff_const))))
  exact hs.continuous

/-- The actual weak (dξ) wedge term in (W14) is controlled by the
localized tensor multiplier and the Hilbert--Schmidt mass of the
corrected tensor on that same band. -/
theorem round_local_weak_wedge_pair (hn : 0 < n) {t C : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C) (S : Set (Amb n)) (hS : MeasurableSet S)
    {dξ : Amb n → Amb n} (hd : MemLp dξ 2 (round n))
    (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x, x ∉ S → η x = 0) →
      (∫ x,(η x)^2*‖dξ x‖^2 ∂round n) ≤ C*(∫ x,t⁻¹*(η x)^2+‖gradS η x‖^2 ∂round n))
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : ∀ x, x ∉ S → χ x = 0)
    {Z : Amb n → End n} (hZ : AEStronglyMeasurable Z (round n))
    (hZlp : MemLp (fun x ↦ tensorCoordinates (Z x)) 2 (round n))
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V) :
    |∫ x, χ x*⟪wedgeRankThree (dξ x) (Z x),V x⟫_ℝ ∂round n| ≤
      2*Real.sqrt (∫ x in S,hsSq (Z x) ∂round n) * Real.sqrt
        (C*(∫ x,(t⁻¹*(χ x)^2+2*‖gradS χ x‖^2)*‖V x‖^2
          +2*(χ x)^2*rankThreeGradientSq V x ∂round n)) := by
  let μ := round n
  let σ := μ.restrict S
  let A x := ‖tensorCoordinates (Z x)‖
  let B x := |χ x| *‖V x‖*‖dξ x‖
  let F x := χ x*⟪wedgeRankThree (dξ x) (Z x),V x⟫_ℝ
  let H x := (t⁻¹*(χ x)^2+2*‖gradS χ x‖^2)*‖V x‖^2+
    2*(χ x)^2*rankThreeGradientSq V x
  have hAL : MemLp A 2 σ := hZlp.norm.mono_measure Measure.restrict_le_self
  have hBV : Continuous (fun x ↦ |χ x| *‖V x‖) := hχ.continuous.abs.mul hV.continuous.norm
  obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hBV.continuousOn
  have hBL : MemLp B 2 μ := by
    apply (hd.norm.const_mul K).mono' (hBV.aestronglyMeasurable.mul hd.aestronglyMeasurable.norm)
    filter_upwards [hK] with x hx
    change ‖(|χ x| *‖V x‖)*‖dξ x‖‖ ≤ K*‖dξ x‖
    rw [norm_mul,Real.norm_of_nonneg (norm_nonneg (dξ x))]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hBσ : MemLp B 2 σ := hBL.mono_measure Measure.restrict_le_self
  have hDom (x : Amb n) : |F x| ≤ 2*(A x*B x) := by
    rw [show F x = χ x*⟪wedgeRankThree (dξ x) (Z x),V x⟫_ℝ from rfl,abs_mul]
    have hW := wedgeRankThree_norm_le (dξ x) (Z x)
    have hZ' : Real.sqrt (hsSq (Z x)) = A x := Real.sqrt_sq (norm_nonneg _)
    rw [hZ'] at hW
    calc
      _ ≤ |χ x| *(‖wedgeRankThree (dξ x) (Z x)‖*‖V x‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |χ x| *((2*‖dξ x‖*A x)*‖V x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) (abs_nonneg _)
      _ = _ := by unfold B; ring
  have hFm : AEStronglyMeasurable F σ := by
    have hDm : AEStronglyMeasurable dξ σ := hd.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hW := continuous_wedgeRankThree.comp_aestronglyMeasurable (hDm.prodMk (hZ.mono_measure Measure.restrict_le_self))
    exact hχ.continuous.aestronglyMeasurable.mul (hW.inner hV.continuous.aestronglyMeasurable)
  have hAB : Integrable (fun x ↦ A x*B x) σ := hAL.integrable_mul hBσ
  have hFI : Integrable F σ := (hAB.const_mul 2).mono' hFm
    (ae_of_all σ fun x ↦ by simpa only [Real.norm_eq_abs] using hDom x)
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hAL hBσ
  have hBnonneg (x : Amb n) : 0 ≤ B x := by unfold B; positivity
  simp only [abs_of_nonneg (hBnonneg _)] at hCS
  have hCS' : (∫ x,A x*B x ∂σ) ≤
      Real.sqrt (∫ x,hsSq (Z x) ∂σ)*Real.sqrt (∫ x,B x^2 ∂σ) := by
    simpa only [A,hsSq,abs_of_nonneg (norm_nonneg _)] using hCS
  have hUpper : (∫ x,B x^2 ∂σ) ≤ C*(∫ x,H x ∂μ) := by
    have hm := rankThree_local_multiplier_length hn ht hC S hd hMul hχ hSupp hV hT
    have he : (∫ x,B x^2 ∂σ) = ∫ x,B x^2 ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [B,hSupp _ hx])
    rw [he]
    simpa only [B,mul_pow,sq_abs,H] using hm
  have hFwhole : (∫ x,F x ∂σ) = ∫ x,F x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [F,hSupp _ hx])
  rw [show (∫ x,F x ∂μ) = (∫ x,F x ∂σ) from hFwhole.symm]
  have hMain := abs_integral_le_integral_abs.trans
    (integral_mono hFI.abs (hAB.const_mul 2) hDom)
  rw [integral_const_mul] at hMain
  have hSqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUpper) (Real.sqrt_nonneg (∫ x,hsSq (Z x) ∂σ))
  exact hMain.trans ((mul_le_mul_of_nonneg_left (hCS'.trans hSqrt) (by norm_num)).trans_eq (by
    change _ = 2*Real.sqrt (∫ x,hsSq (Z x) ∂σ)*Real.sqrt (C*(∫ x,H x ∂μ))
    ring))

/-- Smooth-input specialization of the physical weak wedge estimate. -/
theorem round_local_wedge_pair (hn : 0 < n) {t C : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C) (S : Set (Amb n)) (hS : MeasurableSet S)
    {dξ : Amb n → Amb n} (hd : MemLp dξ 2 (round n))
    (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x, x ∉ S → η x = 0) →
      (∫ x,(η x)^2*‖dξ x‖^2 ∂round n) ≤ C*(∫ x,t⁻¹*(η x)^2+‖gradS η x‖^2 ∂round n))
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : ∀ x, x ∉ S → χ x = 0)
    {Z : Amb n → End n} (hZ : Continuous Z)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V) :
    |∫ x, χ x*⟪wedgeRankThree (dξ x) (Z x),V x⟫_ℝ ∂round n| ≤
      2*Real.sqrt (∫ x in S,hsSq (Z x) ∂round n) * Real.sqrt
        (C*(∫ x,(t⁻¹*(χ x)^2+2*‖gradS χ x‖^2)*‖V x‖^2
          +2*(χ x)^2*rankThreeGradientSq V x ∂round n)) :=
  round_local_weak_wedge_pair hn ht hC S hS hd hMul hχ hSupp hZ.aestronglyMeasurable
    (memLp_roundSupport (round_support n) (tensorCoordinates.toContinuousLinearMap.continuous.comp hZ)) hV hT

end YauGap.Geometry
