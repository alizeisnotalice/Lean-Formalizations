module

public import Gap.Geometry.CommonAngularCutoffBridge
public import Gap.Geometry.CommonCurvatureRealW20
public import Gap.Angular.W20LogIntegration

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonInitialAngle (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (W : Amb n → ℝ) (w : ℝ) :=
  RoundNormal.angularI n hn ρ A 0 ((W*commonProfileMask X h (Real.exp w)) ∘ radial n)
    ((commonRetainedWeight X W (Real.exp w)) ∘ radial n)

def commonFullAngle (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (W : Amb n → ℝ) (w : ℝ) :=
  ∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (z*Real.exp w)
    ((W*commonProfileMask X h (Real.exp w)) ∘ radial n) (W ∘ radial n)

def commonCappedAngle (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (W : Amb n → ℝ) (w : ℝ) :=
  ∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*Real.exp w) (cutoffTime (Real.exp w)))
    ((W*commonProfileMask X h (Real.exp w)) ∘ radial n) ((commonRetainedWeight X W (Real.exp w)) ∘ radial n)

def commonW20Curvature (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (W : Amb n → ℝ) (w : ℝ) :=
  ∫ l in Ioo 0 (cutoffTime (Real.exp w)),timeKernel (Real.exp w) l*
    actualAngularCurvature (ρ := ρ) (A := A) hn l
      (W*commonProfileMask X h (Real.exp w)) (commonRetainedWeight X W (Real.exp w))

def commonW20FirstBudget (X : CommonPhysicalSources hn p pair s ι) (c C M : ℝ) : ℝ :=
  (commonCutoffNearCoeff C+angularCutoffFarCoeff C)*s*(X.law univ).toReal+
  commonBandLength c C*M*(∑ i ∈ X.indices,X.c i*(X.component i).M^2*
    ∫ x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x ∂round n)

def CommonW16Pairing (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ)
    (w : ℝ) (F₃ F₁ : ℝ → ℝ) : Prop :=
  let t := Real.exp w
  let U x := 1-sharpHighMovingCutoff s t (X.scale t) x
  ∃ hG : VolumeHOne (X.weight*commonProfileMask X h t) (commonProfileJet X h t),
  ∃ hH : VolumeHOne (X.weight*U) (commonRetainedJet X t),
  ∀ z : ℝ,
    let μ := rotationTimeMixture hn 0 (singleMellinCap w z)
    F₃ z = angularRankThreePair μ (angularCurlSource pair (volumeHOneAngularJet hG))
        (angularCurlSource pair (volumeHOneAngularJet hH)) ∧
      F₁ z = angularVectorPair μ (angularCurrentSource pair (volumeHOneAngularJet hG))
        (angularCurrentSource pair (volumeHOneAngularJet hH))

theorem common_profile_early_zero (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {a b : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hSupp : ∀ z ∉ Icc a b,h z = 0) :
    ∃ w₀ : ℝ, ∀ w ≤ w₀, ∀ x, ‖x‖ = Real.sqrt n → commonProfileMask X h (Real.exp w) x = 0 := by
  obtain ⟨δ,hδ,hZero⟩ := actual_common_primitive_cutoff_initial_zero X hs ha h
    (fun r hr => hSupp r fun hr' => hr.not_ge hr'.1)
  refine ⟨Real.log δ,fun w hw x hx => ?_⟩
  exact hZero _ ⟨Real.exp_pos _,(Real.le_log_iff_exp_le hδ).mp hw⟩ _ hx

set_option maxHeartbeats 2300000 in
/-- Integrate the common W20 identity with its actual W16 pairings. -/
theorem common_full_w20_log_bound (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ X.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1) (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (96*b) ≤ 3*(-Real.log T))
    {h : ℝ → ℝ} (m : CommonMask X (a/4) (96*b) T 1 (commonProfileMask X h))
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b,h z = 0)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight) (hLaw : raw (ρ*W) = X.law)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ᵐ x ∂round n, X.weight x ≤ M)
    {F₃ F₁ : ℝ → ℝ → ℝ}
    (hDual : ∀ w ≤ Real.log T, CommonW16Pairing X h w (fun z => F₃ z w) (fun z => F₁ z w))
    {KDual KMixed : ℝ} :
    let μ := volume.restrict (Iic (Real.log T))
    let J₃ w := ∫ z in Ioi (1:ℝ),(96/z^97)*F₃ z w
    let J₁ w := ∫ z in Ioi (1:ℝ),(96/z^97)*F₁ z w
    let P := commonFirstMixed X h ∘ Real.exp
    let Q := commonSecondMixed X h W ∘ Real.exp
    let D w := ∫ x,commonProfileTimeDerivative X h (Real.exp w) x ∂X.law
    Integrable J₃ μ → Integrable J₁ μ →
    (∫ w,|J₃ w|+|J₁ w| ∂μ) ≤ KDual →
    Integrable P μ → Integrable Q μ → Integrable D μ →
    (∫ w,D w ∂μ)-(∫ w,P w+Q w ∂μ) ≤ KMixed →
    (∫ w,commonFullAngle X h W w ∂μ)+(∫ w,D w ∂μ) ≤
      commonW20FirstBudget X (a/4) (96*b) M+KDual+KMixed+
        4*b*s*1*commonBandLength (a/4) (96*b)*(∑ i ∈ X.indices,
          X.c i*((X.component i).M^2*‖weightedH2Value p (X.component i).q‖^2)) := by
  intro μ J₃ J₁ P Q D hJ₃ hJ₁ hDB hP hQ hD hDM
  let Init := commonInitialAngle X h W
  let Curv := commonW20Curvature X h W
  let Full := commonFullAngle X h W
  let Cap := commonCappedAngle X h W
  let K := (X.law univ).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hb := ha.trans_le hab
  have hC := B.hc.trans_le B.hcc
  have hs := B.hs
  have hCut' : 2*cutoffTime T ≤ X.U := by
    have h0 : 0 ≤ cutoffTime T := Real.rpow_nonneg B.hT.le _
    linarith only [h0,hCut]
  obtain ⟨_,_,hCap⟩ := common_angular_cutoff_log_bridge X B hT₁ hCut' hN hLog m
    (common_profile_early_zero X B.hs ha hSupp) hW hLaw hK le_rfl
  obtain ⟨hInit,hInitB⟩ := common_w20_initial_real X B m hW hWL hLaw hM hUpper
  obtain ⟨hCurv,hCurvB⟩ := common_w20_curvature_real X ha hab B hCut hSmall₁ hSmall₂
    m hRange hSupp hW hWL hLaw
  have hId : ∀ᵐ w ∂μ, Cap w = Init w+(1/2:ℝ)*J₃ w+J₁ w-(P w+Q w)+Curv w := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    have h := common_signed_pareto_w20 X B hW hWL hLaw m ((Real.le_log_iff_exp_le B.hT).mp hw)
      (F₃ := fun z => F₃ z w) (F₁ := fun z => F₁ z w) (hDual w hw)
    change Cap w = Init w+(1/2:ℝ)*J₃ w+J₁ w-P w-Q w+Curv w at h
    linarith only [h]
  have hCap' : (∫ w,Full w ∂μ) ≤ (∫ w,Cap w ∂μ)+
      (commonCutoffNearCoeff (96*b)+angularCutoffFarCoeff (96*b))*s*K := by
    refine hCap.trans (add_le_add le_rfl ?_)
    have h₁ : T^7/7 ≤ 1 := (div_le_div_of_nonneg_right (pow_le_one₀ B.hT.le hT₁) (by norm_num)).trans (by norm_num)
    have hC₀ : 0 ≤ commonCutoffNearCoeff (96*b)+angularCutoffFarCoeff (96*b) := by
      unfold commonCutoffNearCoeff angularCutoffFarCoeff bandHeatConstant
      positivity
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hC₀ B.hs.le) hK) h₁
  have hResult := angular_log_integral_bound hInit hJ₃ hJ₁ (hP.add hQ) hD hCurv hId
    hCap' hInitB hDB hDM hCurvB
  simpa only [commonW20FirstBudget,one_mul,K] using hResult

end YauGap.Geometry
