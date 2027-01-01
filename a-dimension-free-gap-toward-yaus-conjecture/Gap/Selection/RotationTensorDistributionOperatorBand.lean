module

public import Gap.Selection.RotationTensorLevelOperatorJet
public import Gap.Selection.LpSquareRestriction

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem tensorDistribution_band_of_smooth (hn : 0 < n) (V : MovingHeatLevel n)
    {t : ℝ} (ht : 0 < t) (hTime : 2*t ≤ V.limit) {B : ℝ} (hB : 0 ≤ B) (j : ℝ)
    {scale : ℝ} (hScale : 0 < scale) {M : ℝ}
    (K : tensorSobolevSpace n scale →L[ℝ] tensorSobolevSpace n scale)
    (P : SmoothTensorFields n → SmoothTensorFields n)
    (hLoad : ∀ (Y : tensorSobolevSpace n scale) (F : SmoothTensorFields n),
      TensorDistributionLoad Y F.val → K Y = tensorSobolevJet n scale (P F))
    (hSmooth : ∀ F : SmoothTensorFields n,
      (∀ x, ‖x‖ = Real.sqrt n → B+4 < |V.level t x| → F.val x = 0) →
      ∀ N ≥ (0:ℝ), TensorDualBound scale F.val N →
      Real.sqrt (∫ x in {x | |V.level t x-j| ≤ B+4},
        ‖tensorScaledFullJet scale (P F).val x‖^2 ∂round n) ≤ M*N)
    (Y : tensorSobolevSpace n scale)
    (hY : TensorDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B}) :
    ‖squareRestrict {x | |V.level t x-j| ≤ B} (K Y).val‖ ≤ M*‖Y‖ := by
  have htU := hTime
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.source_mask ht htU hB 0
  obtain ⟨F,f,hFZero,hF,hLim⟩ := tensorDistribution_approximate hn hScale hY hχ
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
    (fun x hx => hχOne x hx.1 (by simpa only [sub_zero] using hx.2))
  let S := {x : Amb n | |V.level t x-j| ≤ B}
  let S₀ := {x : Amb n | |V.level t x-j| ≤ B+4}
  have hAt (k : ℕ) :
      ‖squareRestrict S (K (f k)).val‖ ≤ M*‖f k‖ := by
    rw [hLoad _ _ (hF k)]
    let W := P (F k)
    change ‖squareRestrict S (tensorScaledFullJetLp scale W)‖ ≤ _
    rw [← Real.sqrt_sq (norm_nonneg (squareRestrict S (tensorScaledFullJetLp scale W))),
      squareRestrict_normSq]
    have hEq : (fun x => ‖tensorScaledFullJetLp scale W x‖^2) =ᵐ[(round n).restrict S]
        (fun x => ‖tensorScaledFullJet scale W.val x‖^2) :=
      (ae_restrict_of_ae (tensorScaledFullJetLp_ae scale W)).mono (fun _ hx =>
        congrArg (fun v : TensorValueJet n => ‖v‖^2) hx)
    rw [integral_congr_ae hEq]
    have hI : Integrable (fun x => ‖tensorScaledFullJet scale W.val x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        ((tensorScaledCutJet_continuous scale continuous_const (smoothTensor W)).norm.pow 2)
    have hSet : S ⊆ S₀ := fun x hx => hx.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 4))
    have hLe := setIntegral_mono_set (s := S) (t := S₀) hI.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hSet)
    apply (Real.sqrt_le_sqrt hLe).trans
    exact hSmooth (F k)
      (fun x hx hFar => hFZero k x (hχZero x hx (by simpa only [sub_zero] using hFar)).eq_of_nhds)
      ‖f k‖ (norm_nonneg _) ((hF k).dual hScale.le)
  have hLeft : Tendsto (fun k => ‖squareRestrict S (K (f k)).val‖) atTop
      (𝓝 ‖squareRestrict S (K Y).val‖) :=
    (((continuous_squareRestrict S).comp (continuous_subtypeVal.comp K.continuous)).tendsto Y).comp hLim |>.norm
  have hRight : Tendsto (fun k => M*‖f k‖) atTop
      (𝓝 (M*‖Y‖)) := tendsto_const_nhds.mul hLim.norm
  exact le_of_tendsto_of_tendsto' hLeft hRight hAt

/-- A shorter positive primitive and a scaled positive endpoint both
satisfy the same local jet estimate at any dominating scale. -/
theorem tensorDistribution_band_heat_operators {B : ℝ} (hB : 0 ≤ B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, L ≤ t → 2*(t+L) ≤ V.limit →
    ∀ scale, ∀ hScale : 0 < scale, L ≤ scale →
    ∀ (j : ℝ) (Y : tensorSobolevSpace n scale),
      TensorDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let S := {x : Amb n | |V.level t x-j| ≤ B}
      let P := tensorDistributionPrimitive hn hScale hL.le Y
      let H := tensorDistributionEnd hn hScale hL Y
      (‖P‖ ≤ 3*‖Y‖ ∧ ‖squareRestrict S P.val‖ ≤ C*Real.exp (-c*j^2)*‖Y‖) ∧
      (‖H‖ ≤ 5*‖Y‖ ∧ ‖squareRestrict S H.val‖ ≤ C*Real.exp (-c*j^2)*‖Y‖) := by
  obtain ⟨C,c,hC,hc,hEst⟩ := tensor_level_band_heat_operators (show 0 ≤ B+4 by linarith)
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn V t ht L hL hLt hTime scale hScale hLScale j Y hY S P H
  let J := tensorDistributionPrimitive hn hScale hL.le
  let K := tensorDistributionEnd hn hScale hL
  let PS (F : SmoothTensorFields n) : SmoothTensorFields n :=
    ⟨tensorHeatPrimitive hn L F.val,tensorHeatPrimitive_smooth hn hL.le (smoothTensor F)⟩
  let HS := tensorHeatEndField hn L
  let M := C*Real.exp (-c*j^2)
  have hRatio := (div_le_one hScale).2 hLScale
  have hJ : ‖J‖ ≤ 3 := (tensorDistributionPrimitive_norm hn hScale hL.le).trans (by linarith only [hRatio])
  have hK : ‖K‖ ≤ 5 := (tensorDistributionEnd_norm hn hScale hL).trans (by linarith only [hRatio])
  have htU : 2*t ≤ V.limit := by linarith only [hTime,hL]
  refine ⟨⟨(J.le_opNorm Y).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)),?_⟩,
    ⟨(K.le_opNorm Y).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)),?_⟩⟩
  · exact tensorDistribution_band_of_smooth hn V ht htU hB j hScale J PS
      (fun Y₀ F hF => tensorDistributionPrimitive_load hn hScale hL.le (smoothTensor F) hF)
      (fun F hF N hN hDual => (hEst n hn V t ht L hL hLt hTime scale hScale hLScale j F hF N hN hDual).1)
      Y hY
  · exact tensorDistribution_band_of_smooth hn V ht htU hB j hScale K HS
      (fun Y₀ F hF => tensorDistributionEnd_load hn hScale hL (smoothTensor F) hF)
      (fun F hF N hN hDual => (hEst n hn V t ht L hL hLt hTime scale hScale hLScale j F hF N hN hDual).2)
      Y hY

end YauGap.Selection
