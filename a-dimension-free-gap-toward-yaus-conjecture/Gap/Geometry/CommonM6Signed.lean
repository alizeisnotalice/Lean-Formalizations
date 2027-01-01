module

public import Gap.Geometry.CommonM6TimeSetup

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM6MixedCoeff (a b L₀ : ℝ) (D : ℝ≥0) : ℝ :=
  let B₀ := |commonTimeErrorConstant (a/4) (96*b) D|
  Real.sqrt (commonBandLength (a/4) (96*b))*Real.sqrt (2*(96*b)+2*B₀)+
    Real.sqrt ((L₀*(96*b))*B₀)

def commonM6LinearCost (X : CommonPhysicalSources hn p pair s ι) (a b M : ℝ) (D : ℝ≥0)
    (K : ι → ℝ) : ℝ :=
  commonW20FirstBudget X (a/4) (96*b) M+
    commonPositivePrimitiveConstant (a/4) (96*b)*s*commonStressVariationBudget X K+
    commonCutoffErrorConstant (96*b) (D:ℝ)*s*commonWeightEnergyBudget X K/3+
    4*b*s*1*commonBandLength (a/4) (96*b)*(∑ i ∈ X.indices,
      X.c i*((X.component i).M^2*‖weightedH2Value p (X.component i).q‖^2))

theorem common_m6_mixed_coeff_nonneg (a b L₀ : ℝ) (D : ℝ≥0) :
    0 ≤ commonM6MixedCoeff a b L₀ D := by
  unfold commonM6MixedCoeff
  positivity

private theorem integrable_common_W16_slice {T : ℝ} {F₃ F₁ : ℝ → ℝ → ℝ}
    (hF₃ : Measurable (uncurry F₃)) (hF₁ : Measurable (uncurry F₁))
    (hF : Integrable (fun q : ℝ×ℝ => (96/q.1^97)*(|F₃ q.1 q.2|+|F₁ q.1 q.2|))
      ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Iic (Real.log T))))) :
    Integrable (fun w => ∫ z in Ioi (1:ℝ),(96/z^97)*F₃ z w) (volume.restrict (Iic (Real.log T))) ∧
    Integrable (fun w => ∫ z in Ioi (1:ℝ),(96/z^97)*F₁ z w) (volume.restrict (Iic (Real.log T))) := by
  let μ := volume.restrict (Ioi (1:ℝ))
  let ν := volume.restrict (Iic (Real.log T))
  have hSet : MeasurableSet {q : ℝ×ℝ | q.1 ∈ Ioi (1:ℝ)} := measurable_fst measurableSet_Ioi
  have hA : ∀ᵐ q ∂μ.prod ν, q.1 ∈ Ioi (1:ℝ) := by
    rw [Measure.ae_prod_iff_ae_ae hSet]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hq => ae_of_all _ fun _ => hq
  have hd : Measurable (fun q : ℝ×ℝ => (96:ℝ)/q.1^97) :=
    measurable_const.div (measurable_fst.pow_const 97)
  have hp₀ (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : 0 ≤ (96:ℝ)/z^97 := by
    have := zero_lt_one.trans hz
    positivity
  refine ⟨?_,?_⟩
  · have hI : Integrable (fun q : ℝ×ℝ => (96/q.1^97)*F₃ q.1 q.2) (μ.prod ν) := by
      refine hF.mono' (hd.mul hF₃).aestronglyMeasurable (hA.mono fun q hq => ?_)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp₀ _ hq)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (hp₀ _ hq)
    exact hI.integral_prod_right
  · have hI : Integrable (fun q : ℝ×ℝ => (96/q.1^97)*F₁ q.1 q.2) (μ.prod ν) := by
      refine hF.mono' (hd.mul hF₁).aestronglyMeasurable (hA.mono fun q hq => ?_)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp₀ _ hq)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (hp₀ _ hq)
    exact hI.integral_prod_right

set_option maxHeartbeats 2100000 in
theorem common_m6_signed (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ X.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1) (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (96*b) ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    (K : ι → ℝ) (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1)
    (hSupp : ∀ z ∉ Icc a b,h z = 0)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hDerivative : ∀ z,(deriv h z)^2 ≤ L₀*h z)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight)
    (hLaw : raw (ρ*W) = X.law)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ᵐ x ∂round n, X.weight x ≤ M)
    {E K₀ : ℝ} (hE₀ : 0 ≤ E) (hK₀ : commonTimeErrorMass X ≤ K₀)
    {F₃ F₁ : ℝ → ℝ → ℝ} (hF₃ : Measurable (uncurry F₃)) (hF₁ : Measurable (uncurry F₁))
    (hDual : ∀ w ≤ Real.log T, CommonW16Pairing X h w (fun z => F₃ z w) (fun z => F₁ z w))
    {KDual : ℝ} :
    let μ := volume.restrict (Iic (Real.log T))
    let ζ := volume.restrict (Ioi (1:ℝ))
    let σ := X.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let J₃ w := ∫ z,(96/z^97)*F₃ z w ∂ζ
    let J₁ w := ∫ z,(96/z^97)*F₁ z w ∂ζ
    let d w := commonProfileTimeDerivative X h (Real.exp w)
    let B₀ := |commonTimeErrorConstant (a/4) (96*b) D|
    Integrable (fun q : ℝ×ℝ => (96/q.1^97)*(|F₃ q.1 q.2|+|F₁ q.1 q.2|)) (ζ.prod μ) →
    (∫ w,|J₃ w|+|J₁ w| ∂μ) ≤ KDual →
    Integrable (fun w => ∫ x,d w x ∂X.law) μ →
    Integrable (fun q : ℝ × PhysicalSphere n => d q.1 q.2.val) (μ.prod σ) →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal (commonM6PrimitiveEnergy X h w x) ∂X.law ∂μ) ≤ ENNReal.ofReal E →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal (‖scalePrimitiveGradient X.scale (Real.exp w) x-
        commonRetainedPrimitiveGradient X (Real.exp w) x‖^2)
      ∂X.law.restrict (centralBand (a/4) (96*b) s X.scale (Real.exp w)) ∂μ) ≤ ENNReal.ofReal (B₀*s^2*K₀) →
    (∫ w,commonFullAngle X h W w ∂μ)+(∫ w,∫ x,d w x ∂X.law ∂μ) ≤
      commonM6LinearCost X a b M D K+KDual+
        commonM6MixedCoeff a b L₀ D*(Real.sqrt (s*K₀)*Real.sqrt (s*K₀+E)) := by
  intro μ ζ σ J₃ J₁ d B₀ hF hBudget hDi₁ hDi₂ hU hV
  have hCut' : 2*cutoffTime T ≤ X.U := by
    have hpos : 0 ≤ cutoffTime T := Real.rpow_nonneg B.hT.le _
    linarith only [hCut,hpos]
  let m := common_profile_mask X ha hab B hSmall₁ hh hRange hSupp
  obtain ⟨hPi,hQi,hP,hQ⟩ := common_mixed_w20 X ha hab B hT₁ hCut' hSmall₁ hN hLog hD
    K hK hE hh hRange hSupp hL₀ hDerivative hW hWL hE₀ hK₀ hDi₂ hU hV
  obtain ⟨hJ₃,hJ₁⟩ := integrable_common_W16_slice hF₃ hF₁ hF
  let R := Real.sqrt (s*K₀)*Real.sqrt (s*K₀+E)
  let F := commonPositivePrimitiveConstant (a/4) (96*b)*s*commonStressVariationBudget X K+
      commonCutoffErrorConstant (96*b) (D:ℝ)*s*commonWeightEnergyBudget X K/3
  have hQ' : -(∫ w,(commonSecondMixed X h W ∘ Real.exp) w ∂μ) ≤ F :=
    (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans hQ)
  have hDM : (∫ w,∫ x,d w x ∂X.law ∂μ)-
      (∫ w,(commonFirstMixed X h ∘ Real.exp) w+(commonSecondMixed X h W ∘ Real.exp) w ∂μ) ≤
        commonM6MixedCoeff a b L₀ D*R+F := by
    rw [integral_add hPi hQi]
    change (∫ w,∫ x,d w x ∂X.law ∂μ) ≤
      (∫ w,(commonFirstMixed X h ∘ Real.exp) w ∂μ)+commonM6MixedCoeff a b L₀ D*R at hP
    linarith only [hP,hQ']
  have hB := common_full_w20_log_bound X ha hab B hT₁ hCut hSmall₁ hSmall₂ hN hLog m hRange hSupp
    hW hWL hLaw hM hUpper hDual hJ₃ hJ₁ hBudget hPi hQi hDi₁ hDM
  refine hB.trans_eq ?_
  unfold commonM6LinearCost F
  ring

end YauGap.Geometry
