module

public import Gap.Geometry.CommonFullW20Log
public import Gap.Geometry.CommonW16ProfileCost
public import Gap.Geometry.CommonCentralProfile

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM6TimeEnergy (X : CommonPhysicalSources hn p pair s ι) (T : ℝ) (h : ℝ → ℝ)
    {κ : Type*} [Fintype κ] (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n) :=
  let μ := volume.restrict (Iic (Real.log T))
  let σ := X.law.comap (Subtype.val : PhysicalSphere n → Amb n)
  ∫ q : ℝ × PhysicalSphere n,(commonTimeComponentValues X h r ν (Real.exp q.1) q.2).1 ∂μ.prod σ

def commonM6KeptAngle (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ)
    (W : Amb n → ℝ) (w : ℝ) :=
  ∫ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)),movingHeatTimeDensity (Real.exp w) l*
    RoundNormal.angularIHat n hn ρ A l ((W*commonProfileMask X h (Real.exp w)) ∘ radial n) (W ∘ radial n)

def commonM6PrimitiveEnergy (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ)
    (w : ℝ) (x : Amb n) :=
  h (scalePrimitive X.scale (Real.exp w) x/s)*movingPrimitiveEnergy A X.scale (Real.exp w) x/X.scale (Real.exp w) x

theorem common_law_univ_eq_mass (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) :
    X.law univ = ENNReal.ofReal (∫ x,X.weight x ∂weighted ρ) := by
  unfold CommonPhysicalSources.law
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
    (commonWeight_integrable X hs.le) (ae_of_all _ (X.weight_bounded hs.le).1)]

theorem common_time_error_mass_ge_mass (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) :
    (∫ x,X.weight x ∂weighted ρ) ≤ commonTimeErrorMass X := by
  have hK₀ : 0 ≤ ∫ x,X.weight x ∂weighted ρ := integral_nonneg (X.weight_bounded hs.le).1
  have hK₂ := commonCorrectionMass_nonneg X
  have hEq : (∫ x,commonFisherBase X x ∂weighted ρ) =
      (∫ x,X.weight x ∂weighted ρ)+∫ x,commonRelativeStrain X x ∂weighted ρ :=
    integral_add (commonWeight_integrable X hs.le) (common_relative_strain X hs).1
  have hK₁ : 0 ≤ ∫ x,commonRelativeStrain X x ∂weighted ρ :=
    integral_nonneg_of_ae (common_relative_strain X hs).2.1
  unfold commonTimeErrorMass
  rw [hEq]
  have hRem := mul_nonneg (show 0 ≤ 1+X.U^4 by positivity) hK₂
  linarith only [hK₀,hK₁,hRem]

set_option maxHeartbeats 2100000 in
theorem common_m6_time_setup (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ X.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1) (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    (hN : (4*10^9:ℝ) ≤ -Real.log T) (hLog : Real.log (96*b) ≤ 3*(-Real.log T))
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b,h z = 0)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight)
    {K₀ : ℝ} (hK₀ : commonTimeErrorMass X ≤ K₀) :
    let μ := volume.restrict (Iic (Real.log T))
    let σ := X.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let I := commonM6KeptAngle X h W
    let B₀ := |commonTimeErrorConstant (a/4) (96*b) D|
    let d w := commonProfileTimeDerivative X h (Real.exp w)
    let J := commonRetainedPrimitiveGradient X
    ∃ r : PhysicalSphere n → Fin (n+2) → ℝ, ∃ ν : PhysicalSphere n → Fin (n+2) → Amb n,
      (∀ i, Measurable (r · i) ∧ Measurable (ν · i)) ∧
      (∀ x, (∀ i, 0 ≤ r x i) ∧ (∑ i,r x i) = 1 ∧
        (∀ i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0) ∧
        (∑ i,r x i • rankOne ℝ (ν x i) (ν x i)) = complement A x.val) ∧
      let E := commonM6TimeEnergy X T h r ν
      0 ≤ E ∧ Integrable I μ ∧ Integrable (fun w => ∫ x,d w x ∂X.law) μ ∧
      Integrable (fun q : ℝ × PhysicalSphere n => d q.1 q.2.val) (μ.prod σ) ∧
      (∫ w,I w ∂μ) ≤ E ∧
      (∫⁻ w,∫⁻ x,ENNReal.ofReal (commonM6PrimitiveEnergy X h w x) ∂X.law ∂μ) ≤ ENNReal.ofReal E ∧
      (∫⁻ w,∫⁻ x,ENNReal.ofReal (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂X.law.restrict (centralBand (a/4) (96*b) s X.scale (Real.exp w)) ∂μ) ≤ ENNReal.ofReal (B₀*s^2*K₀) ∧
      (1/1600:ℝ)*E ≤ (∫ w,I w ∂μ)+(∫ w,∫ x,d w x ∂X.law ∂μ)+((200/49)/(a/4))*B₀*(s*K₀) := by
  intro μ σ I B₀ d J
  obtain ⟨r,ν,hm,hR,hErr⟩ := common_w18a X B.hs B.hc B.hcc B.hT hT₁ B.hU hCut
    hSmall₁ hSmall₂ B.small hN hLog hD
  refine ⟨r,ν,hm,hR,?_⟩
  have hK' : 0 ≤ commonTimeErrorMass X := (integral_nonneg (X.weight_bounded B.hs.le).1).trans
    (common_time_error_mass_ge_mass X B.hs)
  have hK : 0 ≤ K₀ := hK'.trans hK₀
  have hB₀ : 0 ≤ B₀ := abs_nonneg _
  have he₀ : 0 ≤ B₀*s^2*K₀ := by positivity
  have hB : (commonTimeErrorConstant (a/4) (96*b) D)*s^2*commonTimeErrorMass X ≤ B₀*s^2*K₀ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg s)) hK').trans
      (mul_le_mul_of_nonneg_left hK₀ (mul_nonneg hB₀ (sq_nonneg _)))
  have hErr' := hErr.trans (ENNReal.ofReal_le_ofReal hB)
  have hErr₃ := (le_add_of_nonneg_left (zero_le : (0:ℝ≥0∞) ≤ _)).trans hErr'
  have hErr₁ := (le_add_of_nonneg_right (zero_le : (0:ℝ≥0∞) ≤ _)).trans hErr'
  have hr : ∀ x, (∀ i,0 ≤ r x i) ∧ ∑ i,r x i = 1 := fun x => ⟨(hR x).1,(hR x).2.1⟩
  have hν x := (hR x).2.2.1
  have hCompl x := (hR x).2.2.2
  have hrm i := (hm i).1
  have hνm i := (hm i).2
  obtain ⟨hE,hI,hD₀,hIE,hU,h19⟩ := common_time_component_budget X ha hab B hT₁ hCut hSmall₁ hSmall₂
    hh hhC hRange hSupp r ν hrm hνm hr hν hCompl hW hWL he₀ hErr₃
  have hDi := (common_time_component_log X ha hab B hT₁ hCut hSmall₁ hSmall₂
    hh hhC hRange hSupp r ν hrm hνm hr hν hCompl).2.2.2.1
  refine ⟨hE,hI,hD₀,hDi,hIE,hU,hErr₁,h19.trans_eq ?_⟩
  have ha' : a/4 ≠ 0 := by positivity
  have he : ((200/49:ℝ)/((a/4)*s))*(B₀*s^2*K₀) =
      ((200/49:ℝ)/(a/4))*B₀*(s*K₀) := by
    field_simp [B.hs.ne',ha'] <;> ring
  rw [he]
  rfl

end YauGap.Geometry
