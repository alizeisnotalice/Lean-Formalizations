module

public import Gap.Geometry.CommonSecondMixedLog
public import Gap.Moving.MixedBudgetNormalization

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_time_error_mass_ge_strain (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) :
    (∫ x,commonRelativeStrain X x ∂weighted ρ) ≤ commonTimeErrorMass X := by
  let τ := weighted ρ
  obtain ⟨hi,h₀,_⟩ := common_relative_strain X hs
  have hK₀ : 0 ≤ ∫ x,X.weight x ∂τ := integral_nonneg (X.weight_bounded hs.le).1
  have hK₂ := commonCorrectionMass_nonneg X
  have hEq : (∫ x,commonFisherBase X x ∂τ) = (∫ x,X.weight x ∂τ)+∫ x,commonRelativeStrain X x ∂τ := by
    exact integral_add (commonWeight_integrable X hs.le) hi
  unfold commonTimeErrorMass
  rw [hEq]
  have hRem := mul_nonneg (show 0 ≤ 1+X.U^4 by positivity) hK₂
  linarith only [hK₀,hRem]

set_option maxHeartbeats 2000000 in
/-- Both true mixed W20 pairings and their sign-sensitive control.
The normalization uses one physical common input budget and no
dimension-dependent bound on either heat gradient. -/
theorem common_mixed_w20 (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 2*cutoffTime T ≤ X.U)
    (hSmall : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (96*b) ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    (K : ι → ℝ) (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1)
    (hSupp : ∀ z ∉ Icc a b,h z = 0)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hDerivative : ∀ z,(deriv h z)^2 ≤ L₀*h z)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight)
    {E K₀ : ℝ} (hE₀ : 0 ≤ E) (hK₀ : commonTimeErrorMass X ≤ K₀) :
    let μ := volume.restrict (Iic (Real.log T))
    let σ := X.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let P := commonFirstMixed X h ∘ Real.exp
    let Q := commonSecondMixed X h W ∘ Real.exp
    let L := L₀*(96*b)
    let B₀ := |commonTimeErrorConstant (a/4) (96*b) D|
    let G := commonBandLength (a/4) (96*b)
    let F := commonPositivePrimitiveConstant (a/4) (96*b)*s*commonStressVariationBudget X K+
      commonCutoffErrorConstant (96*b) (D:ℝ)*s*commonWeightEnergyBudget X K/3
    let R := Real.sqrt (s*K₀)*Real.sqrt (s*K₀+E)
    let d w := commonProfileTimeDerivative X h (Real.exp w)
    let U w x := h (scalePrimitive X.scale (Real.exp w) x/s)*
        movingPrimitiveEnergy A X.scale (Real.exp w) x/X.scale (Real.exp w) x
    let J := commonRetainedPrimitiveGradient X
    Integrable (fun q : ℝ × PhysicalSphere n => d q.1 q.2.val) (μ.prod σ) →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂X.law ∂μ) ≤ ENNReal.ofReal E →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)
      ∂X.law.restrict (centralBand (a/4) (96*b) s X.scale (Real.exp w)) ∂μ) ≤ ENNReal.ofReal (B₀*s^2*K₀) →
    Integrable P μ ∧ Integrable Q μ ∧
      (∫ w,∫ x,d w x ∂X.law ∂μ) ≤
        (∫ w,P w ∂μ)+(Real.sqrt G*Real.sqrt (2*(96*b)+2*B₀)+Real.sqrt (L*B₀))*R ∧
      (∫ w,|Q w| ∂μ) ≤ F := by
  intro μ σ P Q L B₀ G F R d U J hDi hU hV
  let τ := weighted ρ
  let v := X.scale
  let Z w := commonProfileWeightError X h (Real.exp w)
  let M w := movingProfilePrimitiveError A v h s J (Real.exp w)
  let α := Real.sqrt G*Real.sqrt (2*(96*b)+2*B₀)
  let β := Real.sqrt (L*B₀)
  have hb := ha.trans_le hab
  have hK₁ := (common_time_error_mass_ge_strain X B.hs).trans hK₀
  have hK₀' : 0 ≤ K₀ := (integral_nonneg_of_ae (common_relative_strain X B.hs).2.1).trans hK₁
  have hG : 0 ≤ G := commonBandLength_nonneg B.hc B.hcc
  have hL : 0 ≤ L := mul_nonneg hL₀ (by positivity)
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hNorm := actual_mixed_budget_normalization B.hs hK₀' hE₀ (abs_nonneg _) hG hL
    (show 0 ≤ 96*b by positivity) hU hV
  have hz₀ := common_weight_mixed_log_budget X ha hab B hSmall hh hRange hSupp hW hWL
  have hz : (∫⁻ w,∫⁻ x,ENNReal.ofReal |Z w x| ∂τ ∂μ) ≤ ENNReal.ofReal (α*R) := by
    refine hz₀.trans ?_
    refine le_trans ?_ hNorm.1
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hK₁ hG)) (by norm_num : (0:ℝ) ≤ 1/2)) _
  have he : (∫⁻ w,∫⁻ x,ENNReal.ofReal |M w x| ∂X.law ∂μ) ≤ ENNReal.ofReal (β*R) :=
    (common_profile_mixed_error_log X ha hab B hSmall hh (fun z => (hRange z).1) hSupp hL₀ hDerivative).trans hNorm.2
  obtain ⟨hPi,hP⟩ := common_first_mixed_log X B.hs B.hT B.hU hW hWL hh
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hR)
    (mul_nonneg (Real.sqrt_nonneg _) hR) hDi hz he
  obtain ⟨hQi,hQ⟩ := common_second_mixed_log X ha hab B hT₁ hCut hSmall hN hLog hD K hK hE hh hRange hSupp hW hWL
  exact ⟨hPi,hQi,hP.trans_eq (by dsimp only [P, Function.comp_apply]; ring),hQ⟩

end YauGap.Geometry
