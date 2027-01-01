module

public import Gap.Angular.CommonShortCurvatureReal
public import Gap.Angular.CommonShortAnglesReal
public import Gap.Angular.CommonShortMixedSecond
public import Gap.Angular.W20LogIntegration

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal NNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 2100000 in
/-- The signed common short-fraction W20 estimate, with the first mixed
gradient kept on the left and every other term paid by its physical budget. -/
theorem common_short_angular_signed_budget (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) (hT₁ : T ≤ 1) (hCut : 2*cutoffTime T ≤ Q.U)
    (hN : (10^9 : ℝ)*9 ≤ -Real.log T) (hLog : Real.log C ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) (K : ι → ℝ)
    (hK : ∀ i ∈ Q.indices, ‖weightedH2Value p (Q.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ Q.indices, (∫ x,⟪A x (roundH2Gradient (Q.component i).u x),roundH2Gradient (Q.component i).u x⟫_ℝ
      ∂weighted ρ) ≤ 9*K i)
    {f : ℝ → ℝ} (m : CommonMask Q c C T 1 (commonScaleFactor Q f))
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) (hLaw : raw (ρ*W) = Q.law)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ᵐ x ∂round n, Q.weight x ≤ M)
    {η : ℝ} (hη : η ∈ Ioc 0 1)
    {F₃ F₁ : ℝ → ℝ}
    (hDual : ∀ t ∈ Ioc 0 T,
      ∃ hG : VolumeHOne (Q.weight*commonScaleFactor Q f t) (commonScaleChargeJet Q f t),
      ∃ hV : VolumeHOne (Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s t (Q.scale t) x)) (commonRetainedJet Q t),
      let κ := rotationTimeMixture hn 0 (η*t)
      F₃ t = angularRankThreePair κ (angularCurlSource pair (volumeHOneAngularJet hG))
        (angularCurlSource pair (volumeHOneAngularJet hV)) ∧
      F₁ t = angularVectorPair κ (angularCurrentSource pair (volumeHOneAngularJet hG))
        (angularCurrentSource pair (volumeHOneAngularJet hV)))
    (hF₃m : Measurable F₃) (hF₁m : Measurable F₁)
    (hDualI : Integrable (fun t ↦ |F₃ t|+|F₁ t|) (logTime T))
    {KD : ℝ} (hDualB : (∫ t,|F₃ t|+|F₁ t| ∂logTime T) ≤ KD) :
    let G t := W*commonScaleFactor Q f t
    let H := commonRetainedWeight Q W
    let I t := RoundNormal.angularI n hn ρ A (η*t) ((G t) ∘ radial n) (W ∘ radial n)
    let J t := ∫ x,⟪commonScaleChargeJet Q f t x,A x (stressHeatPrimitiveGradient (weighted ρ) (H t) t (η*t) x)⟫_ℝ ∂weighted ρ
    let N := commonBandLength c C*M*(∑ i ∈ Q.indices,Q.c i*(Q.component i).M^2*
      ∫ x,chargeDefectDensity ρ (weightedH2Value p (Q.component i).q) A x ∂round n)
    let X := commonPositivePrimitiveConstant c C*s*commonStressVariationBudget Q K+
      commonCutoffErrorConstant C (D:ℝ)*s*commonWeightEnergyBudget Q K/3
    let Y := commonPositivePrimitiveConstant c C*s*(Q.law univ).toReal
    Integrable J (logTime T) ∧
    (∫ t,I t ∂logTime T)+(∫ t,J t ∂logTime T) ≤
      commonCutoffNearCoeff C*s*(Q.law univ).toReal+N+KD+X+Y := by
  intro G H I J N X Y
  let τ := logTime T
  let Init t := RoundNormal.angularI n hn ρ A 0 ((G t) ∘ radial n) ((H t) ∘ radial n)
  let Ret t := RoundNormal.angularI n hn ρ A (η*t) ((G t) ∘ radial n) ((H t) ∘ radial n)
  let Curv t := ∫ l in Ioo 0 (η*t),timeKernel t l*
    actualAngularCurvature (ρ := ρ) (A := A) hn l (G t) (H t)
  have hL (t : ℝ) (ht : t ∈ Ioc 0 T) : η*t ∈ Ioc 0 t :=
    ⟨mul_pos hη.1 ht.1,mul_le_of_le_one_left ht.1.le hη.2⟩
  obtain ⟨_,hRet,hAngle⟩ := common_short_angles_real Q B hT₁ hCut hN hLog m hW hLaw hη
  obtain ⟨h₀I,h₀B⟩ := common_w20_initial_real Q B m hW hWL hLaw hM hUpper
  have h₀ : Integrable Init τ := by
    rw [show τ = _ from Comparison.logTime_map B.hT]
    exact (Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff).2 h₀I
  have hInit : (∫ t,Init t ∂τ) ≤ N := by
    rw [show τ = _ from Comparison.logTime_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]
    simpa only [one_mul] using h₀B
  have hLm : Measurable (fun t : ℝ ↦ η*t) := measurable_id.const_mul η
  obtain ⟨_,hCurv,hCurvB⟩ := common_short_curvature_real Q B m hW hLaw (fun t ↦ η*t) hLm
  obtain ⟨JH,hJHm,hJHE,hJHa,hJHB⟩ := common_short_second_mixed_budget Q B hT₁ hCut hN hLog hD K hK hE
    m hW hWL hLaw hLm (fun t ht ↦ ⟨(hL t ht).1,(hL t ht).2.trans (cutoffTime_ge ht.1 (ht.2.trans hT₁))⟩)
  have hJH : Integrable JH τ := hJHa.mono' hJHm.aestronglyMeasurable (ae_of_all _ fun t ↦ by
    rw [Real.norm_eq_abs])
  have hF₃ : Integrable F₃ τ :=
    hDualI.mono' hF₃m.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs]
      exact le_add_of_nonneg_right (abs_nonneg (F₁ t)))
  have hF₁ : Integrable F₁ τ :=
    hDualI.mono' hF₁m.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs]
      exact le_add_of_nonneg_left (abs_nonneg (F₃ t)))
  have hId : ∀ᵐ t ∂τ, Ret t = Init t+(1/2:ℝ)*F₃ t+F₁ t-(J t+JH t)+Curv t := by
    filter_upwards [ae_time T] with t ht
    obtain ⟨hG,hH,hP⟩ := hDual t ht
    have he := common_short_scale_W20 Q B ht (hL t ht) hW hWL hLaw (m.mask t ht) hG hH hP
    change Ret t = Init t+(1/2)*F₃ t+F₁ t-J t-
      (∫ x,⟪commonRetainedJet Q t x,A x (stressHeatPrimitiveGradient (weighted ρ) (G t) t (η*t) x)⟫_ℝ ∂weighted ρ)+Curv t at he
    rw [← hJHE t ht] at he
    linarith only [he]
  have hJ : Integrable J τ := by
    have hh := (((((h₀.add (hF₃.const_mul (1/2:ℝ))).add hF₁).sub hJH).add hCurv).sub hRet)
    refine hh.congr (hId.mono fun t ht ↦ ?_)
    change Init t+(1/2)*F₃ t+F₁ t-JH t+Curv t-Ret t = J t
    linarith only [ht]
  have hMix : (∫ t,J t ∂τ)-(∫ t,J t+JH t ∂τ) ≤ X := by
    rw [integral_add hJ hJH]
    have hJHLe' := (integral_mono (hJH.neg) hJHa (fun t ↦ neg_le_abs (JH t))).trans hJHB
    change (∫ t,-JH t ∂τ) ≤ X at hJHLe'
    rw [integral_neg] at hJHLe'
    linarith only [hJHLe']
  exact ⟨hJ,angular_log_integral_bound h₀ hF₃ hF₁ (hJ.add hJH) hJ hCurv hId
    hAngle hInit hDualB hMix hCurvB⟩

end YauGap.Geometry
