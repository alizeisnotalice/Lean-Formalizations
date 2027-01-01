module

public import Gap.Geometry.CommonM6PhysicalGradient
public import Gap.Geometry.CommonM6Angles
public import Gap.Geometry.CommonM6Signed
public import Gap.Angular.CommonW16Normalize

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM6RootCoeff (c C D₁ : ℝ) :=
  let L := commonBandLength c C
  let U := Components.traceConstant C
  Real.sqrt (2*L*(1+C)+8*U)+D₁*Real.sqrt (4*U*(L+1))

def commonM6NonlinearCoeff (a b c C L₀ D₁ : ℝ) (D : ℝ≥0) :=
  commonM6MixedCoeff a b L₀ D+commonM6RootCoeff c C D₁*Real.sqrt (max 1 (L₀*(96*b)))

def commonM6FinalConstant (a b c C C₀ L₀ D₁ : ℝ) (D : ℝ≥0) :=
  let P := commonM6NonlinearCoeff a b c C L₀ D₁ D
  (1+97*C₀)*3200*(((200/49)/(a/4))*|commonTimeErrorConstant (a/4) (96*b) D|+
      commonAngleParetoCost (1/6400) 1 (a/4) (96*b)+1+P+1600*P^2)

structure CommonM6Budget (X : CommonPhysicalSources hn p pair s ι)
    (a b T M : ℝ) (D : ℝ≥0) (D₃ D₀ : ι → ℝ) (y : ι → RoundDomain n) (K : ι → ℝ) (K₀ : ℝ) : Prop where
  time : commonTimeErrorMass X ≤ K₀
  linear : commonM6LinearCost X a b M D K ≤ s*K₀
  curl : (∑ i ∈ X.indices,Real.sqrt (X.c i)*Real.sqrt (D₃ i)*
    Real.sqrt (commonComponentGlobalCurlBudget X T y i))^2 ≤ s*K₀
  shifted : (∑ i ∈ X.indices,D₀ i*Real.sqrt (X.c i)*
    Real.sqrt (commonBandLength 1 64*commonComponentGlobalCurlBudget X T y i+
      s*(∫ x,(X.component i).weight x ∂weighted ρ))) ≤ Real.sqrt (s*K₀)
  fisher : s*(∑ i ∈ X.indices,X.c i*(∫ x,componentFisherBase (X.component i) x ∂weighted ρ)) ≤ s*K₀
  mixed : s*commonBandLength 1 64*(∫ x,commonFisherBase X x ∂weighted ρ)+
      s*(∫ x,X.weight x ∂weighted ρ) ≤ s*K₀

theorem common_transport_subrange (X : CommonPhysicalSources hn p pair s ι)
    {c C c' C' T : ℝ} (B : Transport.Range X c C T)
    (hc' : 0 < c') (hcc' : c' ≤ C') (hC' : C' ≤ C) : Transport.Range X c' C' T :=
  ⟨B.hs,hc',hcc',B.hT,B.hU,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC' (Real.exp_nonneg _)) (by norm_num : 0 ≤ (2:ℝ)^52))
        (pow_nonneg B.hT.le _)).trans B.small⟩

private theorem common_w16_normalize_energy {k E L P : ℝ} (hk : 0 ≤ k) (hE : 0 ≤ E)
    (hP : 0 ≤ P) :
    P*Real.sqrt k*Real.sqrt (k+L*E) ≤
      (P*Real.sqrt (max 1 L))*(Real.sqrt k*Real.sqrt (k+E)) := by
  let D := max 1 L
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hDE : k+L*E ≤ D*(k+E) := by
    have h₁ := le_mul_of_one_le_left hk hD₁
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right 1 L) hE
    rw [mul_add]
    exact add_le_add h₁ h₂
  have hB := Real.sqrt_le_sqrt hDE
  rw [Real.sqrt_mul hD] at hB
  exact (mul_le_mul_of_nonneg_left hB (mul_nonneg hP (Real.sqrt_nonneg _))).trans_eq (by ring)

set_option maxHeartbeats 4200000 in
theorem common_m6_closure (X : CommonPhysicalSources hn p pair s ι)
    {a b c C c₀ C₀ T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (B : Transport.Range X c C T) (B₀ : Transport.Range X c₀ C₀ T)
    (hca : c ≤ a/4) (hbC : 96*b ≤ C) (hC₀ : C₀ ≤ 96*b)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ X.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1) (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (96*b) ≤ 3*(-Real.log T))
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b,h z = 0)
    (hPlateau : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∈ centralBand c₀ C₀ s X.scale t →
      h (scalePrimitive X.scale t x/s) = 1)
    {L₀ Lf : ℝ} (hL₀ : 0 ≤ L₀) (hDerivative : ∀ z,(deriv h z)^2 ≤ L₀*h z)
    (hLf : 0 ≤ Lf) (hDf : ∀ z, |deriv h z| ≤ Lf)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    (K : ι → ℝ) (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ᵐ x ∂round n, X.weight x ≤ M)
    {D₃ D₀ : ι → ℝ} {D₁ : ℝ} (hD₀ : ∀ i ∈ X.indices, 0 ≤ D₀ i) (hD₁ : 0 ≤ D₁)
    (y : ι → RoundDomain n) {K₀ : ℝ}
    (hK₀ : CommonM6Budget X a b T M D D₃ D₀ y K K₀)
    {F₃ F₁ : ℝ → ℝ → ℝ} (hF₃ : Measurable (uncurry F₃)) (hF₁ : Measurable (uncurry F₁))
    (hDual : ∀ w ≤ Real.log T, CommonW16Pairing X h w (fun z => F₃ z w) (fun z => F₁ z w)) :
    let μ := volume.restrict (Iic (Real.log T))
    let ζ := volume.restrict (Ioi (1:ℝ))
    let J₃ w := ∫ z,(96/z^97)*F₃ z w ∂ζ
    let J₁ w := ∫ z,(96/z^97)*F₁ z w ∂ζ
    let E₀ := ∫ t,commonW16RootCost X c C h t ∂logTime T
    Integrable (fun q : ℝ×ℝ => (96/q.1^97)*(|F₃ q.1 q.2|+|F₁ q.1 q.2|)) (ζ.prod μ) →
    (∫ w,|J₃ w|+|J₁ w| ∂μ) ≤ commonW16ProfileBound X c C T D₃ D₀ D₁ y E₀ →
    commonScaleGradientBudget B₀ ≤ ENNReal.ofReal (commonM6FinalConstant a b c C C₀ L₀ D₁ D*K₀) := by
  intro μ ζ J₃ J₁ E₀ hProd hPair
  have hb := ha.trans_le hab
  have Bb := common_transport_subrange X B (show 0 < a/4 by positivity)
    (show a/4 ≤ 96*b by linarith only [hab,hb]) hbC
  have hCN : 0 ≤ C := (B.hc.trans_le B.hcc).le
  have hKp : 0 ≤ K₀ := ((integral_nonneg (X.weight_bounded B.hs.le).1).trans
    (common_time_error_mass_ge_mass X B.hs)).trans hK₀.time
  let k := s*K₀
  have hk : 0 ≤ k := mul_nonneg B.hs.le hKp
  obtain ⟨W,hW,hWL,hLaw⟩ := exists_common_density X B.hs.le
  have hMass : (X.law univ).toReal ≤ K₀ := by
    rw [common_law_univ_eq_mass X B.hs,ENNReal.toReal_ofReal (integral_nonneg (X.weight_bounded B.hs.le).1)]
    exact (common_time_error_mass_ge_mass X B.hs).trans hK₀.time
  have hN' : (4*10^9:ℝ) ≤ -Real.log T := by linarith only [hN]
  obtain ⟨r,ν,hm,hR,hE₀,hIi,hDi,hDip,hIE,hU,hV,h19⟩ := common_m6_time_setup X ha hab Bb hT₁ hCut
    hSmall₁ hSmall₂ hN' hLog hh hhC hRange hSupp hD hW hWL hK₀.time
  let E := commonM6TimeEnergy X T h r ν
  let e := ((200/49)/(a/4))*|commonTimeErrorConstant (a/4) (96*b) D|
  let P := commonM6NonlinearCoeff a b c C L₀ D₁ D
  let S := commonM6RootCoeff c C D₁
  let R := commonAngleParetoCost (1/6400) 1 (a/4) (96*b)
  let V := commonAngleParetoCost 1 1 (a/4) (96*b)
  let L := 3200*(e+R+1+P+1600*P^2)
  have hS : 0 ≤ S := by unfold S commonM6RootCoeff; positivity
  have hP : 0 ≤ P := add_nonneg (common_m6_mixed_coeff_nonneg _ _ _ _)
    (mul_nonneg hS (Real.sqrt_nonneg _))
  have hR₀ : 0 ≤ R := commonAngleParetoCost_nonneg (by norm_num) zero_le_one Bb.hc Bb.hcc
  have hV₀ : 0 ≤ V := commonAngleParetoCost_nonneg (by norm_num : (0:ℝ) < 1) zero_le_one Bb.hc Bb.hcc
  have hS₀ : 0 ≤ commonM6TailCoeff (96*b) := by unfold commonM6TailCoeff; positivity
  have hCm := common_profile_mask X ha hab Bb hSmall₁ hh hRange hSupp
  obtain ⟨hIn,hKJ,hTail,hForward,hReverse⟩ := common_m6_angles X ha Bb hT₁ hCm hSupp hW hLaw hKp hMass hIi
  have hRoot : s*E₀ ≤ L₀*(96*b)*E := (common_W16_profile_root_budget X B ha hab hca hbC
    hh hhC hRange hSupp hL₀ hDerivative hLf hDf hW hWL hE₀ hU).2
  have hLE : 0 ≤ L₀*(96*b)*E := mul_nonneg (mul_nonneg hL₀ (by positivity)) hE₀
  have hPair₁ := common_W16_profile_budget_normalize X B hD₀ hD₁ y hk hLE hRoot
    hK₀.curl hK₀.shifted hK₀.fisher hK₀.mixed
  have hPair₂ := common_w16_normalize_energy (L := L₀*(96*b)) hk (show 0 ≤ E from hE₀) hS
  have hPair₃ := hPair.trans (hPair₁.trans hPair₂)
  have h20 := common_m6_signed X ha hab Bb hT₁ hCut hSmall₁ hSmall₂ hN hLog hD K hK hE
    hh hRange hSupp hL₀ hDerivative hW hWL hLaw hM hUpper hE₀ hK₀.time hF₃ hF₁ hDual
    hProd hPair₃ hDi hDip hU hV
  have h20' : (∫ w,commonFullAngle X h W w ∂μ)+
      (∫ w,∫ x,commonProfileTimeDerivative X h (Real.exp w) x ∂X.law ∂μ) ≤
        1*k+P*Real.sqrt k*Real.sqrt (k+E) := by
    have he := h20.trans (add_le_add (add_le_add hK₀.linear le_rfl) le_rfl)
    exact he.trans_eq (by unfold P commonM6NonlinearCoeff; ring)
  obtain ⟨hBound,_,_⟩ := actual_W3_absorb hE₀ hIn hk hR₀ hS₀ hV₀ zero_le_one hP
    hIE hKJ hTail hForward hReverse h19 h20'
  have hEg : E ≤ L*k := hBound
  have hExtract := common_m6_gradient_log X ha hab B₀.hc B₀.hcc hC₀ Bb
    hT₁ hCut hSmall₁ hSmall₂ hh hhC hRange hSupp hPlateau r ν (fun i => (hm i).1) (fun i => (hm i).2)
    (fun x => ⟨(hR x).1,(hR x).2.1⟩) (fun x => (hR x).2.2.1) (fun x => (hR x).2.2.2)
  apply common_m6_log_to_physical_gradient X B₀
  refine hExtract.trans (ENNReal.ofReal_le_ofReal ?_)
  change (1+97*C₀)*E ≤ _
  have hCC : 0 ≤ 1+97*C₀ := by have := B₀.hc.trans_le B₀.hcc; positivity
  exact (mul_le_mul_of_nonneg_left hEg hCC).trans_eq (by unfold commonM6FinalConstant L k; ring)

end YauGap.Geometry
