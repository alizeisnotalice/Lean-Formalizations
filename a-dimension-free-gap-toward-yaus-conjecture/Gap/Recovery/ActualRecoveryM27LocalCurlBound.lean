module

public import Gap.Recovery.ActualRecoveryM27LocalCurvature
public import Gap.Recovery.ActualRecoveryM27Wedge
public import Gap.Endpoint.ActualResidualCurlBound

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

set_option maxHeartbeats 1250000 in
/-- Literal M:27 localized curl inequality. Its first and curvature
terms need only the corrected Hessian and the original gradient on
the true eta support. The charge term uses its positive heat trace
and the actual intrinsic weak cutoff gradient. -/
theorem actual_recovery_M27_local_curl_bound (hn : 2≤n)
    (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s : ℝ} (hs : 0<s)
    (f b η : Amb n→ℝ) (dη : Amb n→Amb n)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (hη : VolumeHOne η dη) (hηm : Measurable η)
    (hBox : ∀ᵐ x ∂round n, η x∈Icc (0:ℝ) 1)
    {t C U : ℝ} (ht : 0<t) (ht₁ : t≤1) (hC : 0≤C) (hU : 0≤U)
    (hMul : ∀ {w : Amb n→ℝ}, ContDiff ℝ ∞ w →
      (∫ x,w x^2*‖dη x‖^2 ∂round n)≤C*(∫ x,t⁻¹*w x^2+‖gradS w x‖^2 ∂round n))
    (hE : Integrable (fun x=>⟪A x (dη x),dη x⟫_ℝ) (weighted ρ))
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t
      (fun y=>ρ y*({y|0<η y}.indicator b y)^2) x≤ENNReal.ofReal U)
    {Y : Amb n→RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    let dg x := b x • dη x+η x • gradS b x
    let Z := correctedTensor ρ A s f b
    let S := {x|η x≠0}
    |∫ x,normalTensorSobolevPair ρ (η*b) A dg Y x ∂round n|≤
      ((3*Real.sqrt 10+2*Real.sqrt (2*C))*Real.sqrt (∫ x in S,hsSq (Z x) ∂round n)+
       2*s*Real.sqrt t*Real.sqrt (∫ x in S,‖gradS f x‖^2 ∂round n)+
       Real.sqrt (2*∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ)*
       Real.sqrt (2*U/(1-Real.exp (-1))))*
       Real.sqrt (∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  intro dg Z S
  let μ := round n
  have hn₀ : 0<n := by omega
  let hvol := isotropic_round_stress hn₀
  let H := ∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂μ
  let H₂ := ∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂μ
  let V x := normalChargeTensor ρ A b x
  let Q x := (-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (gradS f x) (proj x)
  let B := Real.sqrt (∫ x in S,hsSq (Z x) ∂μ)
  let D := Real.sqrt (∫ x in S,‖gradS f x‖^2 ∂μ)
  let E := Real.sqrt (2*∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ)
  have hZ : Continuous Z := by
    unfold Z correctedTensor
    exact ((contDiff_covD (contDiff_gradS hf)).continuous.const_smul s).add
      ((pair.1.continuous.mul hb.continuous).smul (continuous_complement pair.2.1.continuous))
  obtain ⟨hG,P,hP,hcurl⟩ := actual_recovery_M27_localized_curl_identity hn₀ pair s f b hf hb η dη hη hBox
  have hIdent : (∫ x,normalTensorSobolevPair ρ (η*b) A dg Y x ∂μ)=
      curlAgainstSmooth hn₀ hY (weakNormalChargeTensor hn₀ pair hG) :=
    ((weak_normal_charge_tensor_exists hn₀ pair hG).choose_spec.2 ⟨Y,hY⟩).symm
  obtain ⟨hIZ,hIV,hIC,hEq⟩ := hcurl Y hY
  have hInt : Integrable (fun x=>‖Y x‖^2) μ := hvol.integrable (hY.continuous.norm.pow 2)
  have hGrad : Integrable (rankThreeGradientSq Y) μ := hvol.integrable (rankThreeGradientSq_continuous hY)
  have hLie : Integrable (rankThreeLieEnergy Y) μ := hvol.integrable (rankThreeLieEnergy_continuous hY)
  have hG₀ (x : Amb n) : 0≤rankThreeGradientSq Y x := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hmass : (∫ x,‖Y x‖^2 ∂μ)≤t*H := by
    unfold H
    rw [integral_add (hInt.const_mul t⁻¹) hGrad,integral_const_mul,mul_add,← mul_assoc,
      mul_inv_cancel₀ ht.ne',one_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (integral_nonneg hG₀))
  have hH₂ : H₂≤2*H := by
    unfold H₂ H
    rw [← integral_const_mul]
    apply integral_mono ((hInt.const_mul t⁻¹).add (hGrad.const_mul 2))
      (((hInt.const_mul t⁻¹).add hGrad).const_mul 2)
    intro x
    change t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x≤2*(t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x)
    linarith only [mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg ‖Y x‖)]
  have hSqrtH : rankThreeRoundH1 t Y≤Real.sqrt 10*Real.sqrt H := by
    unfold rankThreeRoundH1
    simp_rw [rankThreeJet_normSq]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤10),← integral_const_mul]
    apply Real.sqrt_le_sqrt
    rw [← integral_const_mul,← integral_add hLie (hInt.const_mul t⁻¹)]
    apply integral_mono_ae (hLie.add (hInt.const_mul t⁻¹)) (((hInt.const_mul t⁻¹).add hGrad).const_mul _)
    filter_upwards [round_support n] with x hx
    have hInv := mul_le_mul_of_nonneg_right ((one_le_inv₀ ht).2 ht₁) (sq_nonneg ‖Y x‖)
    have hR := rankThreeLieEnergy_upper hn₀ hY hTan hx
    change rankThreeLieEnergy Y x+t⁻¹*‖Y x‖^2≤10*(t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x)
    linarith only [hInv,hR,hG₀ x]
  have hNP : ‖P‖≤B := actual_recovery_localized_corrected_mass hn₀ hηm hBox hZ hP
  have hFirst : |curlAgainstSmooth hn₀ hY P|≤3*Real.sqrt 10*B*Real.sqrt H := by
    refine (curlAgainstSmooth_bound hn₀ hY P ht ht₁).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hSqrtH (by norm_num)) hNP
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hW₁ : |∫ x,⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ ∂μ|≤2*Real.sqrt (2*C)*B*Real.sqrt H := by
    have hh := actual_recovery_supported_corrected_wedge hn₀ hη hηm ht hC hMul hZ hY hTan
    change _≤2*B*Real.sqrt (C*H₂) at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH₂ hC)) (by positivity)).trans_eq ?_)
    rw [show C*(2*H)=(2*C)*H by ring,Real.sqrt_mul (by positivity : 0≤2*C)]
    ring
  have hW₂ : |∫ x,⟪Y x,Geometry.wedgeRankThree (dη x) (V x)⟫_ℝ ∂μ|≤
      E*Real.sqrt (2*U/(1-Real.exp (-1)))*Real.sqrt H := by
    have hh := actual_recovery_M27_supported_wedge hn₀ p pair b η hb hηm dη hη (hBox.mono fun _ h=>h.1) hE ht hU hHeat hY hTan
    change _≤E*Real.sqrt ((U/(1-Real.exp (-1)))*H₂) at hh
    have hβ : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH₂ (div_nonneg hU hβ.le))) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [show (U/(1-Real.exp (-1)))*(2*H)=(2*U/(1-Real.exp (-1)))*H by ring,
      Real.sqrt_mul (by positivity : 0≤2*U/(1-Real.exp (-1)))]
    ring
  have hCurv : |∫ x,s*η x*⟪Y x,Q x⟫_ℝ ∂μ|≤2*s*Real.sqrt t*D*Real.sqrt H := by
    have hh := actual_recovery_M27_supported_curvature hn hηm hBox hf hY.continuous s hs.le
    change _≤2*s*D*Real.sqrt (∫ x,‖Y x‖^2 ∂μ) at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass) (by positivity)).trans_eq ?_)
    rw [Real.sqrt_mul ht.le]; ring
  change |∫ x,normalTensorSobolevPair ρ (η*b) A dg Y x ∂μ|≤_
  change curlAgainstSmooth hn₀ hY (weakNormalChargeTensor hn₀ pair hG)=
    curlAgainstSmooth hn₀ hY P-(∫ x,⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ-
      ⟪Y x,Geometry.wedgeRankThree (dη x) (V x)⟫_ℝ+s*η x*⟪Y x,Q x⟫_ℝ ∂μ) at hEq
  change Integrable (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ) μ at hIZ
  change Integrable (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (V x)⟫_ℝ) μ at hIV
  change Integrable (fun x=>s*η x*⟪Y x,Q x⟫_ℝ) μ at hIC
  have hadd := integral_add (hIZ.sub hIV) hIC
  simp only [Pi.sub_apply] at hadd
  have hsub := integral_sub hIZ hIV
  rw [hIdent,hEq,hadd,hsub]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add hFirst ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hW₁ hW₂)) hCurv))).trans_eq ?_
  change _ = ((3*Real.sqrt 10+2*Real.sqrt (2*C))*B+2*s*Real.sqrt t*D+E*Real.sqrt (2*U/(1-Real.exp (-1))))*Real.sqrt H
  ring

end YauGap.Recovery
