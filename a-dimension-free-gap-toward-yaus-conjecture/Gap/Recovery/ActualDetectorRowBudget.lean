module

public import Gap.Recovery.DetectorLocalCosts
public import Gap.Recovery.RecoveryLocalVolumeBudgets

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff InnerProductSpace TensorProduct

variable {n : ℕ}

/-- The detector inequality with its literal M.25/M.27 budgets. The
original corrected tensor is sampled only where the cutoff is active. -/
theorem actual_detector_row_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, ∀ (hn : 0 < n) {ρ : Amb n → ℝ}
      {A : Amb n → End n}, SmoothPair ρ A →
      ∀ {f b g ψ β : Amb n → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ b → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ ψ → Continuous β → (∀ᵐ x ∂round n, 0 ≤ ψ x ∧ ψ x ≤ β x) →
      ∀ {s t r γ c : ℝ}, 0 < s → 0 < t → t ≤ 1 → 0 < r → 0 < γ → 0 ≤ c →
      (∀ x, ‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS f x) →
      (∀ x, ‖x‖ = Real.sqrt n → ψ x ≠ 0 → b x = g x) →
      ∀ (μ ε : Measure (Amb n)) [IsFiniteMeasure μ] [IsFiniteMeasure ε],
      (∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) →
      (ENNReal.ofReal c • μ ≤
        (weighted ρ).withDensity (fun y => ENNReal.ofReal (max (g y) 0)) + ε) →
      let U := s⁻¹ • recoveryHeatPrimitive hn (fun y => ρ y*g y) (r*t)
      let Z := correctedTensor ρ A s f b
      let R := correctedTensor ρ A s U g -
        tensorRotationHeat hn (Real.toNNReal (r*t)) (normalChargeTensor ρ A g)
      let ν := heatObservationLaw μ (r*t)
      let χ := detectorBufferedCutoff 2 ψ
      let B := {x | 0 < β x}
      let W := (s/t)*(round n).real B
      let E := s*(∫ x, ‖gradS ψ x‖^2 ∂round n)
      let J := (1/s)*(∫ x in B,hsSq (Z x) ∂round n)
      let H := (1/s)*(∫ x,hsSq (R x) ∂round n)
      c*μ.real univ ≤ (2*K*γ)*(Real.sqrt W*Real.sqrt E)+Real.sqrt W*Real.sqrt J+
        Real.sqrt W*Real.sqrt H + c*ν.real {x | χ x ≠ 1} +
        c*ν.real {x | γ < Real.sqrt t*‖gradS (f-U) x‖} +
        ε.real univ + ∫ y,max (-g y) 0 ∂weighted ρ := by
  obtain ⟨K,hK,hGrad⟩ := detector_buffered_derivative_cost
  refine ⟨K,hK,?_⟩
  intro n hn ρ A hPair f b g ψ β hf hb hg hψ hβ hψB s t r γ c hs ht ht₁ hr hγ hc hCharge hLoc μ ε hμf hεf hμ hDom
  let χ := detectorBufferedCutoff 2 ψ
  let B := {x | 0 < β x}
  let W := (s/t)*(round n).real B
  let U := s⁻¹ • recoveryHeatPrimitive hn (fun y => ρ y*g y) (r*t)
  let Z := correctedTensor ρ A s f b
  let R := correctedTensor ρ A s U g -
    tensorRotationHeat hn (Real.toNNReal (r*t)) (normalChargeTensor ρ A g)
  have hχ := (detectorBufferedCutoff_smooth 2 hψ).continuous
  have hB : MeasurableSet B := measurableSet_lt measurable_const hβ.measurable
  have hPos : ∀ᵐ x ∂round n, 0 ≤ χ x ∧ χ x ≤ 1 := ae_of_all _ (detectorBufferedCutoff_bounds 2 ψ)
  have hZero : ∀ᵐ x ∂round n, x ∉ B → χ x = 0 := by
    filter_upwards [hψB] with x hx hxB
    have he : ψ x = 0 := le_antisymm (hx.2.trans (le_of_not_gt hxB)) hx.1
    exact detectorBufferedCutoff_zero (by rw [he]; norm_num)
  have hU : ContDiff ℝ ∞ U :=
    (recoveryHeatPrimitive_smooth hn (hPair.1.mul hg) (r*t)).const_smul s⁻¹
  have hC {p q : Amb n → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
      Continuous (correctedTensor ρ A s p q) :=
    ((contDiff_covD (contDiff_gradS hp)).continuous.const_smul s).add
      ((hPair.1.continuous.mul hq.continuous).smul (continuous_complement hPair.2.1.continuous))
  have hZ : Continuous Z := hC hf hb
  have hR : Continuous R := (hC hU hg).sub (tensorRotationHeat_contDiff hn (Real.toNNReal (r*t))
    (normalChargeTensor_smooth hPair hg)).continuous
  have hZ₁ := detector_tensor_cost_le hZ hχ hPos hB hZero hs ht ht₁
  have hR₁ := detector_tensor_cost_le hR hχ hPos hB hZero hs ht ht₁
  have hR₂ : (∫ x in B,hsSq (R x) ∂round n) ≤ ∫ x,hsSq (R x) ∂round n :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => (sq_nonneg ‖R x‖).trans
      (round_opNorm_sq_le_hsSq _)) ((Smoothing.round_param n).integrable (continuous_hsSq.comp hR))
  have hR₃ := hR₁.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR₂ (div_nonneg (by norm_num) hs.le))) (Real.sqrt_nonneg W))
  have hZT : (∫ x,χ x*(‖Z x‖+‖R x‖) ∂round n) ≤
      Real.sqrt W*Real.sqrt (1/s*(∫ x in B,hsSq (Z x) ∂round n)) +
        Real.sqrt W*Real.sqrt (1/s*(∫ x,hsSq (R x) ∂round n)) := by
    simp_rw [mul_add]
    have hi₁ : Integrable (fun x => χ x*‖Z x‖) (round n) :=
      (Smoothing.round_param n).integrable (hχ.mul hZ.norm)
    have hi₂ : Integrable (fun x => χ x*‖R x‖) (round n) :=
      (Smoothing.round_param n).integrable (hχ.mul hR.norm)
    rw [integral_add hi₁ hi₂]
    exact add_le_add hZ₁ hR₃
  have hd := hGrad hψ hβ hψB hs ht hγ.le
  have he := actual_buffered_charge_detection hn hPair hf hb hg hψ hs ht hr hγ hc hCharge hLoc μ ε hμ hDom
  dsimp only at he hd ⊢
  linarith only [he,hd,hZT]

namespace RecoveryGradientList

variable {ι : Type*} [MeasurableSpace ι]

omit [MeasurableSpace ι] in
/-- The scalar detector gradient event is the norm event of the very
same short-time fixed bivector under the physical sample law. -/
theorem shortLocalField_norm (L : RecoveryGradientList n ι) (hn : 0 < n)
    (g : ι → ℝ → Amb n → ℝ) {i : ι} {t r : ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hρ : ContDiff ℝ ∞ L.ρ) (hg : ContDiff ℝ ∞ (g i t)) :
    let U := L.s⁻¹ • recoveryHeatPrimitive hn (fun y => L.ρ y*g i t y) (r*t)
    ‖L.shortLocalField hn g (i,t,r,x)‖ = Real.sqrt t*‖gradS (L.f i-U) x‖ := by
  let J := recoveryHeatPrimitive hn (fun y => L.ρ y*g i t y) (r*t)
  let U := L.s⁻¹ • J
  have hU : ContDiff ℝ ∞ U := (recoveryHeatPrimitive_smooth hn (hρ.mul hg) (r*t)).const_smul L.s⁻¹
  have hG : L.shortLocalField hn g (i,t,r,x) =
      Real.sqrt t • sphereBivector n x (gradS (L.f i-U) x) := by
    change Real.sqrt t • sphereBivectorCLM n x (gradS (L.f i) x) -
      (Real.sqrt t/L.s) • sphereBivectorCLM n x (gradS J x) =
      Real.sqrt t • sphereBivectorCLM n x (gradS (L.f i-U) x)
    rw [recovery_gradS_sub (L.f_smooth i) hU,map_sub,smul_sub]
    unfold U
    rw [gradS_const_smul,map_smul,smul_smul,div_eq_mul_inv]
  have hTan : ⟪gradS (L.f i-U) x,x⟫_ℝ = 0 := proj_tangent hn hx _
  rw [hG,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sphereBivector_norm_sq_tangent hn hx hTan)]

end RecoveryGradientList

end YauGap.Recovery
