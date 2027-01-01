module

public import Gap.Endpoint.CommonEnergyOccupancy
public import Gap.Endpoint.WeakFirstProjectionDual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ y a : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

set_option maxHeartbeats 1000000 in
/-- The first term of (P:25) for a true common moving finite family
and physical weak multipliers. The actual amplitude localization
supplies the uniform time overlap and cancels each squared level. -/
theorem actual_weak_first_projection_sum (S : ℕ → CommonPhysicalSources hn p pair s ι)
    (I : Finset ℕ) {c C T N K : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C) (hT₀ : 0 ≤ T)
    (hT : ∀ i ∈ I, 2*T ≤ (S i).U) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hy : ContDiff ℝ ∞ y) (ha : ContDiff ℝ ∞ a)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → -s*lapS y x=ρ x*a x)
    (m : ℕ → ℝ → Amb n → ℝ) (dm : ℕ → ℝ → Amb n → Amb n)
    (hm : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, VolumeHOne (m i t) (dm i t))
    (hmB : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂round n, |m i t x| ≤ N)
    (hSupp : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂round n,
      ¬(a x/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧ x ∈ centralBand c C s (S i).scale t) →
        m i t x=0 ∧ dm i t x=0)
    (hMul : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (∫ x,‖dm i t x‖^2*‖Y x‖^2 ∂round n) ≤ K*roundFieldCost n t Y) :
    let W := 3*(8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48)
    let X i t x := ((amplitudeLevel i)⁻¹*(ρ x*m i t x)) • A x (gradS a x)
    (∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2*∫⁻ t,
      ENNReal.ofReal (roundTangentDualNorm n t (X i t)^2) ∂logTime T) ≤
        ENNReal.ofReal (W*(4*(K+N^2))*(∫ x,hsSq (correctedTensor ρ A s y a x) ∂round n))+
        ENNReal.ofReal (W*(2*N^2)*s^2*T*(∫ x,‖gradS y x‖^2 ∂round n)) := by
  let ν := logTime T
  let μ := round n
  let Y := smoothRoundH2 μ (round_support n) y hy
  let L := 8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48
  let W := 3*L
  let E i t := {x | a x/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
    x ∈ centralBand c C s (S i).scale t}
  let X i t x := ((amplitudeLevel i)⁻¹*(ρ x*m i t x)) • A x (gradS a x)
  let Z x := hsSq (correctedTensor ρ A s y a x)
  let G x := ‖gradS y x‖^2
  let α := 4*(K+N^2)
  let β := 2*s^2*N^2*T
  let B x := α*Z x+β*G x
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hZ : Continuous Z :=
    ((tensorCoordinatesCLM n).continuous.comp
      (((contDiff_roundHess hy).const_smul s).add
        ((pair.1.mul ha).smul (contDiff_proj.sub pair.2.1))).continuous).norm.pow 2
  have hG : Continuous G := (contDiff_gradS hy).continuous.norm.pow 2
  have hB : Continuous B := (hZ.const_mul α).add (hG.const_mul β)
  have hB₀ (x : Amb n) : 0 ≤ B x :=
    add_nonneg (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hβ (sq_nonneg _))
  have hZi := (isotropic_round_stress hn).integrable hZ
  have hGi := (isotropic_round_stress hn).integrable hG
  have hBi := (isotropic_round_stress hn).integrable hB
  have hy' : ∀ᵐ x ∂μ, s*roundH2D n Y x=ρ x*a x := by
    filter_upwards [roundH2D_smooth_ae hy,round_support n] with x hD hx
    rw [hD,← hCharge x hx]
    ring
  have hZa : (fun x => ‖roundGraphCorrectedTensor A pair.2.1.continuous s Y x‖^2) =ᵐ[μ] Z := by
    filter_upwards [roundGraphCorrectedTensor_ae pair.2.1.continuous s Y,
      roundH2Hess_smooth_ae hy,hy'] with x hx hess hY
    change ‖roundGraphCorrectedTensor A pair.2.1.continuous s Y x‖^2 = _
    rw [hx,hess,hY]
    rfl
  have hGa : roundH2Gradient Y =ᵐ[μ] gradS y :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hy).continuous).coeFn_toLp
  have hBound (i : ℕ) (hi : i ∈ I) :
      ENNReal.ofReal (amplitudeLevel i)^2*∫⁻ t,
        ENNReal.ofReal (roundTangentDualNorm n t (X i t)^2) ∂ν ≤
          ∫⁻ t,∫⁻ x in E i t,ENNReal.ofReal (B x) ∂μ ∂ν := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    let D := E i t
    have hD : MeasurableSet D :=
      (measurableSet_Icc.preimage (ha.continuous.measurable.div_const (amplitudeLevel i))).inter
        (Transport.band_measurable (S i) hs.le c C t)
    have hM := amplitudeLevel_pos i
    have hP := weak_first_projection_dual_bound hn pair hs.le ht.1 hM hN hK
      Y ha hy' (hm i hi t ht) (hmB i hi t ht) D hD (hSupp i hi t ht) (hMul i hi t ht)
    change (roundTangentDualNorm n t (X i t))^2 ≤ (amplitudeLevel i)⁻¹ ^ 2*
      (α*(∫ x in D,‖roundGraphCorrectedTensor A pair.2.1.continuous s Y x‖^2 ∂μ)+
        2*s^2*N^2*t*(∫ x in D,‖roundH2Gradient Y x‖^2 ∂μ)) at hP
    rw [integral_congr_ae (ae_restrict_of_ae hZa),
      integral_congr_ae (ae_restrict_of_ae (hGa.mono fun _ hx => congrArg (fun v => ‖v‖^2) hx))] at hP
    have hCancel : (amplitudeLevel i)^2*((amplitudeLevel i)⁻¹)^2=1 := by
      rw [← mul_pow,mul_inv_cancel₀ hM.ne',one_pow]
    have hP' := mul_le_mul_of_nonneg_left hP (sq_nonneg (amplitudeLevel i))
    rw [← mul_assoc,hCancel,one_mul] at hP'
    have hBnd :
        (amplitudeLevel i)^2*(roundTangentDualNorm n t (X i t))^2 ≤ ∫ x in D,B x ∂μ := by
      change _ ≤ ∫ x in D,α*Z x+β*G x ∂μ
      rw [integral_add (hZi.const_mul α).restrict (hGi.const_mul β).restrict,
        integral_const_mul,integral_const_mul]
      apply hP'.trans (add_le_add_right ?_ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*s^2*N^2))
        (integral_nonneg fun _ => sq_nonneg _)
    have hExp := ENNReal.ofReal_le_ofReal hBnd
    rw [ENNReal.ofReal_mul (sq_nonneg (amplitudeLevel i)), ENNReal.ofReal_pow hM.le,
      ofReal_integral_eq_lintegral_ofReal hBi.restrict (Eventually.of_forall hB₀)] at hExp
    exact hExp
  have hOcc := common_amplitude_density_occupancy S I hs hc hcc hT (round_support n)
    ha.continuous.measurable hB.measurable.ennreal_ofReal
  have hS := (Finset.sum_le_sum hBound).trans hOcc
  have hL : 0 ≤ L := by
    unfold L
    have hCC : c ≤ (2^52 : ℝ)*C := hcc.trans (le_mul_of_one_le_left (hc.le.trans hcc) (by norm_num))
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hc).mpr hcc)))
      (div_nonneg (Real.log_nonneg ((one_le_div hc).mpr hCC)) (by norm_num))
  have hW : 0 ≤ W := by unfold W; positivity
  have hEq : (3:ℝ≥0∞)*ENNReal.ofReal L = ENNReal.ofReal W := by
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  change _ ≤ (3:ℝ≥0∞)*ENNReal.ofReal L*(∫⁻ x,ENNReal.ofReal (B x) ∂μ) at hS
  rw [hEq,← ofReal_integral_eq_lintegral_ofReal hBi (Eventually.of_forall hB₀),
    ← ENNReal.ofReal_mul hW] at hS
  change _ ≤ ENNReal.ofReal (W*∫ x,α*Z x+β*G x ∂μ) at hS
  have hzi : 0 ≤ ∫ x,Z x ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hgi : 0 ≤ ∫ x,G x ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [integral_add (hZi.const_mul α) (hGi.const_mul β),integral_const_mul,
    integral_const_mul,mul_add] at hS
  change _ ≤ ENNReal.ofReal (W*(α*(∫ x,Z x ∂μ))+W*(β*(∫ x,G x ∂μ))) at hS
  rw [← mul_assoc W α,← mul_assoc W β,
    ENNReal.ofReal_add (mul_nonneg (mul_nonneg hW hα) hzi)
      (mul_nonneg (mul_nonneg hW hβ) hgi)] at hS
  change _ ≤ ENNReal.ofReal (W*α*(∫ x,Z x ∂μ))+
    ENNReal.ofReal (W*(2*N^2)*s^2*T*(∫ x,G x ∂μ))
  rw [show W*β*(∫ x,G x ∂μ) = W*(2*N^2)*s^2*T*(∫ x,G x ∂μ) by unfold β; ring] at hS
  exact hS

end YauGap.Endpoint
