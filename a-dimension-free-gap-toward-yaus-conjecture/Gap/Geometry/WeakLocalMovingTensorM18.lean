module

public import Gap.Geometry.WeakLocalTensorTimeSum
public import Gap.Geometry.LocalJetNormRescale
public import Gap.Geometry.TensorBorelM15
public import Gap.Selection.RankOneBorelM15

/-! # The local tensor estimate for weak supported physical source distributions -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.RankOne
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

structure WeakLocalMovingLoads (hn : 0 < n) (V : MovingHeatLevel n) (b T h : ℝ) where
  current : (r : ℝ) → rankThreeSobolevSpace n (h*Real.exp r)
  curvature : (r : ℝ) → tensorSobolevSpace n (h*Real.exp r)
  curl : (r : ℝ) → rankThreeSobolevSpace n (h*Real.exp r)
  currentWeak : ∀ r, IsWeakVector hn (current r)
  currentSupport : ∀ r, Real.exp r ≤ T →
    WeakVectorSupported (current r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ b}
  curvatureSupport : ∀ r, Real.exp r ≤ T →
    TensorDistributionSupported (curvature r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ b}
  curlSupport : ∀ r, Real.exp r ≤ T →
    RankThreeDistributionSupported (curl r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ b}
  currentBorel : ∀ W : SmoothTangent n,
    Measurable (fun r => ⟪current r,rankThreeSobolevJet n (h*Real.exp r) (smoothEmbed n W)⟫_ℝ)
  curvatureBorel : ∀ W : SmoothTensorFields n,
    Measurable (fun r => ⟪curvature r,tensorSobolevJet n (h*Real.exp r) W⟫_ℝ)
  curlBorel : ∀ W : SmoothRankThreeFields n,
    Measurable (fun r => ⟪curl r,rankThreeSobolevJet n (h*Real.exp r) W⟫_ℝ)

variable {hn : 0 < n} {V : MovingHeatLevel n} {b T h : ℝ}

def WeakLocalMovingLoads.currentJet (Q : WeakLocalMovingLoads hn V b T h) (hh : 0 < h)
    (r : ℝ) : LocalCurrentJetLp n :=
  let H : 0 < h*Real.exp r := mul_pos hh (Real.exp_pos _)
  rankOneNativeJet hn zero_lt_one (rankThreeRescale n H (rankThreeDistributionPrimitive hn H H.le (Q.current r)))

def WeakLocalMovingLoads.curvatureJet (Q : WeakLocalMovingLoads hn V b T h) (hh : 0 < h)
    (r : ℝ) : LocalCurvatureJetLp n :=
  let H : 0 < h*Real.exp r := mul_pos hh (Real.exp_pos _)
  (tensorRescale n H (tensorDistributionPrimitive hn H H.le (Q.curvature r))).val

def WeakLocalMovingLoads.curlJet (Q : WeakLocalMovingLoads hn V b T h) (hh : 0 < h)
    (r : ℝ) : rankThreeRoundH1JetClosure n :=
  let H : 0 < h*Real.exp r := mul_pos hh (Real.exp_pos _)
  let X := rankThreeRescale n H (rankThreeDistributionPrimitive hn H H.le (Q.curl r))
  ⟨X.val,(RankOne.rankThreeRoundH1JetClosure_eq n).symm ▸ X.property⟩

def WeakLocalMovingLoads.correctedTensor (Q : WeakLocalMovingLoads hn V b T h) (hh : 0 < h)
    (r : ℝ) : Lp (TensorCoordinates n) 2 (round n) :=
  weakLocalCorrectedTensor hn (Q.currentJet hh r) (Q.curvatureJet hh r) (Q.curlJet hh r)

theorem integrated_unit_jet_cost {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {ν : Measure ℝ} {Z : ℝ → E} {U : ℝ → F} (hm : AEStronglyMeasurable Z ν)
    (hI : Integrable (fun r => ‖U r‖^2) ν) (h : ∀ᵐ r ∂ν, ‖Z r‖ ≤ ‖U r‖) :
    Integrable (fun r => ‖Z r‖^2) ν ∧ (∫ r, ‖Z r‖^2 ∂ν) ≤ ∫ r, ‖U r‖^2 ∂ν := by
  have hsq := h.mono fun r hr => pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hi : Integrable (fun r => ‖Z r‖^2) ν :=
    hI.mono' (hm.norm.pow 2) (hsq.mono fun r hr => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨hi,integral_mono_ae hi hI hsq⟩

set_option maxHeartbeats 1800000 in
theorem weak_local_moving_tensor_m18 {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n)
      (T : ℝ), 0 < T → T ≤ 1 → ∀ (h : ℝ) (hh : 0 < h), h ≤ 1 → 2*(1+h)*T ≤ V.limit →
      ∀ Q : WeakLocalMovingLoads hn V b T h,
      let τ := volume.restrict {r | Real.exp r ≤ T}
      ∀ N₁ N₂ N₃ : ℝ → ℝ,
      Integrable (fun r => (N₁ r)^2) τ → Integrable (fun r => (N₂ r)^2) τ →
      Integrable (fun r => (N₃ r)^2) τ →
      (∀ r, Real.exp r ≤ T → ‖Q.current r‖ ≤ N₁ r ∧ ‖Q.curvature r‖ ≤ N₂ r ∧ ‖Q.curl r‖ ≤ N₃ r) →
      let Z := Q.correctedTensor hh
      ∃ Zsum : Lp (TensorCoordinates n) 2 (round n), Integrable (fun r => ‖Z r‖^2) τ ∧
        (∫ r, ‖Z r‖^2 ∂τ)+‖Zsum‖^2 ≤
          C*((∫ r, (N₁ r)^2 ∂τ)+(∫ r, (N₂ r)^2 ∂τ)+∫ r, (N₃ r)^2 ∂τ) ∧
        ∀ W : SmoothSymTangentTensorFields n,
          Integrable (fun r => ⟪Z r,smoothSymTangentToLp W⟫_ℝ) τ ∧
          ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ r, ⟪Z r,smoothSymTangentToLp W⟫_ℝ ∂τ := by
  obtain ⟨C₁,hC₁,hM₁⟩ := weakVector_Borel_M15 hb
  obtain ⟨C₂,hC₂,hM₂⟩ := tensorDistribution_Borel_M15 hb
  obtain ⟨C₃,hC₃,hM₃⟩ := rankThreeDistribution_Borel_M15 hb
  let C := C₁+C₂+C₃
  have hC : 0 < C := by unfold C; positivity
  refine ⟨7*C,by positivity,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim Q τ N₁ N₂ N₃ hN₁ hN₂ hN₃ hD Z
  let L (r : ℝ) := h*Real.exp r
  have hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
  have hmL : Measurable L := measurable_const.mul Real.measurable_exp
  have hLe : ∀ᵐ r ∂τ, L r ≤ 1 :=
    (ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)).mono fun r hr =>
      (mul_le_of_le_one_left (Real.exp_pos r).le hh₁).trans (hr.trans hT₁)
  obtain ⟨hm₁,S₁,_,hI₁,hE₁,hP₁⟩ := hM₁ n hn V T hT hT₁ h hh hh₁ hLim Q.current
    Q.currentWeak Q.currentSupport Q.currentBorel N₁ hN₁ (fun r hr => (hD r hr).1)
  obtain ⟨S₂,hI₂,hE₂,hP₂⟩ := hM₂ n hn V T hT hT₁ h hh hh₁ hLim Q.curvature
    Q.curvatureSupport Q.curvatureBorel N₂ hN₂ (fun r hr => (hD r hr).2.1)
  obtain ⟨S₃,hI₃,hE₃,hP₃⟩ := hM₃ n hn V T hT hT₁ h hh hh₁ hLim Q.curl
    Q.curlSupport Q.curlBorel N₃ hN₃ (fun r hr => (hD r hr).2.2)
  let U₁ r := rankOneNativeJet hn (hL r) (rankThreeDistributionPrimitive hn (hL r) (hL r).le (Q.current r))
  let U₂ r := tensorDistributionPrimitive hn (hL r) (hL r).le (Q.curvature r)
  let U₃ r := rankThreeDistributionPrimitive hn (hL r) (hL r).le (Q.curl r)
  let J₁ := Q.currentJet hh
  let J₂ := Q.curvatureJet hh
  let J₃ := Q.curlJet hh
  let S₃' : rankThreeRoundH1JetClosure n := ⟨S₃.val,
    (RankOne.rankThreeRoundH1JetClosure_eq n).symm ▸ S₃.property⟩
  let : MeasurableSpace (LocalCurrentJetLp n) := borel _
  let : BorelSpace (LocalCurrentJetLp n) := ⟨rfl⟩
  let : SecondCountableTopology (LocalCurrentJetLp n) := roundLp_two_secondCountable n (ValueJet n)
  let : MeasurableSpace (LocalCurvatureJetLp n) := borel _
  let : BorelSpace (LocalCurvatureJetLp n) := ⟨rfl⟩
  let : SecondCountableTopology (LocalCurvatureJetLp n) := roundLp_two_secondCountable n (TensorValueJet n)
  let : MeasurableSpace (tensorSobolevSpace n 1) := borel _
  let : BorelSpace (tensorSobolevSpace n 1) := ⟨rfl⟩
  let : SecondCountableTopology (Lp (RankThreeValueJet n) 2 (round n)) :=
    roundLp_two_secondCountable n (RankThreeValueJet n)
  let : MeasurableSpace (rankThreeSobolevSpace n 1) := borel _
  let : BorelSpace (rankThreeSobolevSpace n 1) := ⟨rfl⟩
  let : MeasurableSpace (rankThreeRoundH1JetClosure n) := borel _
  let : BorelSpace (rankThreeRoundH1JetClosure n) := ⟨rfl⟩
  have hm₁' : Measurable J₁ := hm₁
  have hm₂' : Measurable J₂ := continuous_subtypeVal.measurable.comp
    (tensorPrimitive_rescaled_borel hn hmL (fun r => (hL r).le) hL Q.curvature Q.curvatureBorel)
  let toCurl (X : rankThreeSobolevSpace n 1) : rankThreeRoundH1JetClosure n :=
    ⟨X.val,(RankOne.rankThreeRoundH1JetClosure_eq n).symm ▸ X.property⟩
  have hCast : Continuous toCurl := continuous_subtypeVal.subtype_mk _
  have hm₃' : Measurable J₃ := hCast.measurable.comp
    (rankThreePrimitive_rescaled_borel hn hmL (fun r => (hL r).le) hL Q.curl Q.curlBorel)
  have hn₁ : ∀ᵐ r ∂τ, ‖J₁ r‖ ≤ ‖U₁ r‖ :=
    hLe.mono fun r hr => rankOneNativeJet_rescale_norm_le hn (hL r) hr _
  have hn₂ : ∀ᵐ r ∂τ, ‖J₂ r‖ ≤ ‖U₂ r‖ :=
    hLe.mono fun r hr => tensorRescale_norm_le (hL r) hr _
  have hn₃ : ∀ᵐ r ∂τ, ‖J₃ r‖ ≤ ‖U₃ r‖ :=
    hLe.mono fun r hr => rankThreeRescale_norm_le (hL r) hr _
  obtain ⟨hi₁,he₁⟩ := integrated_unit_jet_cost (ν := τ) (Z := J₁) (U := U₁)
    hm₁'.aestronglyMeasurable hI₁ hn₁
  obtain ⟨hi₂,he₂⟩ := integrated_unit_jet_cost (ν := τ) (Z := J₂) (U := fun r => (U₂ r).val)
    hm₂'.aestronglyMeasurable hI₂ hn₂
  obtain ⟨hi₃,he₃⟩ := integrated_unit_jet_cost (ν := τ) (Z := J₃) (U := fun r => (U₃ r).val)
    hm₃'.aestronglyMeasurable hI₃ hn₃
  let Zsum := weakLocalCorrectedTensor hn S₁ S₂.val S₃'
  obtain ⟨hI,hEnergy,hPair⟩ := weak_local_corrected_tensor_time_sum hn hm₁'.aestronglyMeasurable
    hm₂'.aestronglyMeasurable hm₃'.aestronglyMeasurable hi₁ hi₂ hi₃ S₁ S₂.val S₃' hP₁ hP₂ hP₃
  refine ⟨Zsum,hI,?_,hPair⟩
  let e₁ := ∫ r,(N₁ r)^2 ∂τ
  let e₂ := ∫ r,(N₂ r)^2 ∂τ
  let e₃ := ∫ r,(N₃ r)^2 ∂τ
  have he₁₀ : (∫ r,‖J₁ r‖^2 ∂τ)+‖S₁‖^2 ≤ C₁*e₁ :=
    (add_le_add he₁ le_rfl).trans hE₁
  have he₂₀ : (∫ r,‖J₂ r‖^2 ∂τ)+‖S₂.val‖^2 ≤ C₂*e₂ :=
    (add_le_add he₂ le_rfl).trans hE₂
  have he₃₀ : (∫ r,‖J₃ r‖^2 ∂τ)+‖S₃'‖^2 ≤ C₃*e₃ :=
    (add_le_add he₃ le_rfl).trans hE₃
  have hc₁ : C₁*e₁ ≤ C*e₁ := mul_le_mul_of_nonneg_right (by unfold C; linarith only [hC₂,hC₃])
    (integral_nonneg (fun _ => sq_nonneg _))
  have hc₂ : C₂*e₂ ≤ C*e₂ := mul_le_mul_of_nonneg_right (by unfold C; linarith only [hC₁,hC₃])
    (integral_nonneg (fun _ => sq_nonneg _))
  have hc₃ : C₃*e₃ ≤ C*e₃ := mul_le_mul_of_nonneg_right (by unfold C; linarith only [hC₁,hC₂])
    (integral_nonneg (fun _ => sq_nonneg _))
  rw [mul_assoc]
  refine hEnergy.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 7))
  change _ ≤ C*(e₁+e₂+e₃)
  rw [mul_add,mul_add]
  linarith only [he₁₀,he₂₀,he₃₀,hc₁,hc₂,hc₃]

end YauGap.Geometry
