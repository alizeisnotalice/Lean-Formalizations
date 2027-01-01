module

public import Gap.Geometry.LocalTensorPrimitives
public import Gap.Selection.RotationTensorSummedLevelHeat

/-! # Actual common-scale curvature primitive estimates used in (M.18) -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 750000 in
theorem actual_local_curvature_summation {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n)
      (T : ℝ), 0 < T → T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
      ∀ P : ℝ → Amb n → End n, (∀ r, ContDiff ℝ ∞ (P r)) →
      let τ := volume.restrict {r | Real.exp r ≤ T}
      let L r := h*Real.exp r
      let F r := localCurvaturePrimitive hn (L r) (P r)
      (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
        B₁ < |V.level (Real.exp r) x| → tensorCurvatureSource (P r) x = 0) →
      ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
      (∀ r, Real.exp r ≤ T →
        0 ≤ N r ∧ TensorDualBound (L r) (tensorCurvatureSource (P r)) (N r)) →
      AEStronglyMeasurable (fun r => (tensorRoundH1 (L r) (F r))^2) τ →
      StronglyMeasurable (Function.uncurry (fun r => tensorScaledCutJet 1 (fun _ => 1) (F r))) →
      AEStronglyMeasurable (fun r => ∫ x, hsSq (F r x) ∂round n) τ →
      let E r := ∫ x, hsSq (F r x) ∂round n
      Integrable E τ ∧ (∫ r,E r ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Amb n → End n, Continuous W →
      Integrable (fun r => roundTensorPair n (F r) W) τ ∧
      |∫ r, roundTensorPair n (F r) W ∂τ| ≤
        C*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,hsSq (W x) ∂round n) := by
  obtain ⟨C,hC,hsum⟩ := tensor_summed_heat_level_jet hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hlim P hP τ L F hSupport N hN hDual hFmeas hJet hEmeas E
  let K r := tensorCurvatureSource (P r)
  have hK (r : ℝ) : ContDiff ℝ ∞ (K r) := tensorCurvatureSource_smooth (hP r)
  have hs := hsum n hn V T hT hT₁ h hh hh₁ hlim K hK hSupport N hN hDual hFmeas hJet
  change (∫ r,(tensorRoundH1 (L r) (F r))^2 ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧ _ at hs
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T := ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hPos (r : ℝ) : 0 ≤ E r := integral_nonneg fun _ => sq_nonneg _
  have hH1 (r : ℝ) (hr : Real.exp r ≤ T) : E r ≤ (tensorRoundH1 (L r) (F r))^2 := by
    have hL : 0 < L r := mul_pos hh (Real.exp_pos _)
    have hL₁ : L r ≤ 1 := (mul_le_of_le_one_left (Real.exp_nonneg r) hh₁).trans (hr.trans hT₁)
    have hInv := (one_le_inv₀ hL).mpr hL₁
    have hE : 0 ≤ ∫ x,‖rotationTensorJet (F r) x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
    unfold tensorRoundH1
    change E r ≤ (Real.sqrt ((∫ x,‖rotationTensorJet (F r) x‖^2 ∂round n)+(L r)⁻¹*E r))^2
    rw [Real.sq_sqrt (add_nonneg hE (mul_nonneg (inv_nonneg.mpr hL.le) (hPos r)))]
    have hm := mul_le_mul_of_nonneg_right hInv (hPos r)
    linarith only [hm,hE]
  have hIntH1 : Integrable (fun r => (tensorRoundH1 (L r) (F r))^2) τ := by
    apply (hN.const_mul 9).mono' hFmeas
    filter_upwards [hAE] with r hr
    have hcl := tensorHeatPrimitive_dual_to_H1 hn (hK r) (mul_pos hh (Real.exp_pos r)).le
      (mul_pos hh (Real.exp_pos r)) (hDual r hr).1 (hDual r hr).2
    have hcl' : tensorRoundH1 (L r) (F r) ≤ 3*N r := by
      change tensorRoundH1 (L r) (F r) ≤ (2+L r/L r)*N r at hcl
      rwa [div_self (ne_of_gt (mul_pos hh (Real.exp_pos r))),show (2:ℝ)+1=3 by norm_num] at hcl
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (tensorRoundH1_nonneg _ _) hcl' 2).trans_eq (by ring)
  have hI : Integrable E τ := hIntH1.mono' hEmeas (hAE.mono fun r hr => by
    rw [Real.norm_of_nonneg (hPos r)]
    exact hH1 r hr)
  refine ⟨hI,(integral_mono_ae hI hIntH1 (hAE.mono hH1)).trans hs.1,?_⟩
  intro W hW
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let w : Amb n → TensorValueJet n := fun x => WithLp.toLp 2 (J (W x),0)
  have hw : Continuous w := (WithLp.prod_continuous_toLp 2 (TensorCoordinates n) (TensorLieJet n)).comp
    ((J.continuous.comp hW).prodMk continuous_const)
  have hNorm (x : Amb n) : ‖w x‖^2 = hsSq (W x) := by
    rw [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
    change ⟪J (W x),J (W x)⟫_ℝ + ⟪(0 : TensorLieJet n),0⟫_ℝ = _
    simp only [inner_zero_right,add_zero,real_inner_self_eq_norm_sq,hsSq]
    rfl
  have hWI : Integrable (fun x => ‖w x‖^2) (round n) :=
    round_integrable_of_continuous (hw.norm.pow 2)
  have hw' := hs.2 w hw.stronglyMeasurable hWI
  have hPoint (r : ℝ) (x : Amb n) : ⟪tensorScaledCutJet 1 (fun _ => 1) (F r) x,w x⟫_ℝ =
      ⟪tensorCoordinates (F r x),tensorCoordinates (W x)⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    change ⟪(Real.sqrt (1 : ℝ)⁻¹*1) • J (F r x),J (W x)⟫_ℝ +
      ⟪(1 : ℝ) • rotationTensorJet (F r) x,(0 : TensorLieJet n)⟫_ℝ = _
    simp only [inv_one,Real.sqrt_one,one_mul,one_smul,inner_zero_right,add_zero,J]
    rfl
  have he (r : ℝ) : (∫ x, ⟪tensorScaledCutJet 1 (fun _ => 1) (F r) x,w x⟫_ℝ ∂round n) =
      roundTensorPair n (F r) W := by
    unfold roundTensorPair
    simp_rw [hPoint]
  change Integrable (fun r => ∫ x, ⟪tensorScaledCutJet 1 (fun _ => 1) (F r) x,w x⟫_ℝ ∂round n) τ ∧
    |∫ r,∫ x, ⟪tensorScaledCutJet 1 (fun _ => 1) (F r) x,w x⟫_ℝ ∂round n ∂τ| ≤
      C*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖w x‖^2 ∂round n) at hw'
  simp_rw [he,hNorm] at hw'
  exact hw'

end YauGap.Geometry
