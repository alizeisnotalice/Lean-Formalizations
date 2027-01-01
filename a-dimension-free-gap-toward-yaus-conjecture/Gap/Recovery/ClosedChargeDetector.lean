module

public import Gap.Recovery.ClosedRecoveryCharge
public import Gap.Recovery.ClosedTraceDetection
public import Gap.Recovery.BorelDetectorLower
public import Gap.Recovery.BufferedChargeDetection

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- The one-row recovery detector with a closed local potential,
a bounded Borel charge and a weak cutoff. The bad set is evaluated
under the actual heat pushforward of the physical starting law. -/
theorem closed_round_charge_detector (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {f b g ψ : Amb n → ℝ} {dψ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (hg : Measurable g)
    (hψm : Measurable ψ) (hψ : VolumeHOne ψ dψ)
    (hψB : ∀ x,‖x‖ = Real.sqrt n → 0 ≤ ψ x ∧ ψ x ≤ 1)
    {G B : ℝ} (hG : ∀ x,‖x‖ = Real.sqrt n → |g x| ≤ G)
    (hB : ∀ x,‖x‖ = Real.sqrt n → |ρ x*g x| ≤ B)
    (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n))
    {s l a c : ℝ} (hs : 0 < s) (hl : 0 < l) (ha : 0 < a) (hc : 0 ≤ c)
    (hCharge : ∀ x,‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS f x)
    (hLocal : ∀ᵐ x ∂round n, ψ x ≠ 0 → b x = g x)
    (μ ε : Measure (Amb n)) [IsFiniteMeasure μ] [IsFiniteMeasure ε]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    (hDom : ENNReal.ofReal c • μ ≤
      (weighted ρ).withDensity (fun y => ENNReal.ofReal (max (g y) 0))+ε) :
    let U := closedRecoveryPrimitive hn hl.le hg₂
    let W := smoothRoundH2 (round n) (round_support n) f hf-s⁻¹ • U
    let S := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)
    let Z := correctedTensor ρ A s f b
    let R := fun x => roundH2Hess U x+normalChargeTensor ρ A g x-S x
    let ν := heatObservationLaw μ l
    c*μ.real univ ≤
      2*s*a*(∫ x,‖dψ x‖ ∂round n)+(∫ x,ψ x*(‖Z x‖+‖R x‖) ∂round n)+
      c*ν.real {x | ψ x ≠ 1 ∨ a < ‖roundH2Gradient W x‖}+ε.real univ+
      ∫ y,max (-g y) 0 ∂weighted ρ := by
  intro U W S Z R ν
  let Y := roundH2Gradient W
  let dY := roundH2Hess W
  let Fs := smoothRoundH2 (round n) (round_support n) f hf
  let U₀ := s⁻¹ • U
  obtain ⟨hS,hR,hTraceR⟩ := closedRecoveryTensorGeometry hn h hg hB hg₂ hl
  have hZ : MemLp Z 2 (round n) := memLp_roundSupport (round_support n)
    (((contDiff_roundHess hf).continuous.const_smul s).add (continuous_normalChargeTensor h hb.continuous))
  have hTraceZ : ∀ᵐ x ∂round n, LinearMap.trace ℝ (Amb n) (Z x).toLinearMap = 0 :=
    (round_support n).mono fun x hx => correctedTensor_trace hn h hx (hCharge x hx)
  have hHess : roundH2Hess W =ᵐ[round n] fun x => hessS f x-s⁻¹ • roundH2Hess U x := by
    have he := Lp.coeFn_sub (roundH2Hess Fs) (s⁻¹ • roundH2Hess U)
    have he' := Lp.coeFn_smul s⁻¹ (roundH2Hess U)
    filter_upwards [he,he',roundH2Hess_smooth_ae hf] with x h₁ h₂ h₃
    change roundH2Hess (Fs-s⁻¹ • U) x = _
    rw [map_sub,map_smul,h₁,Pi.sub_apply,h₂,Pi.smul_apply]
    change roundH2Hess Fs x - _ = _
    rw [h₃]
  have hSplit : ∀ᵐ x ∂round n, ψ x ≠ 0 → s • dY x = Z x-R x-S x := by
    filter_upwards [hHess,hLocal] with x hx hfG hψx
    have hEq : Z x-R x-S x =
        s • hessS f x-roundH2Hess U x := by
      change (s • hessS f x+(ρ x*b x) • complement A x)-
        (roundH2Hess U x+(ρ x*g x) • complement A x-S x)-S x = _
      rw [hfG hψx]
      abel
    change s • roundH2Hess W x = _
    rw [hx,hEq,smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hUpper := round_saturated_trace_detection_closed hn ha hs.le hψ
    ((round_support n).mono fun x hx => (hψB x hx).1)
    (roundH2_gradient_volumeTangentVectorHOne hn W) hZ hR hS (Lp.memLp dY) hSplit
    (hTraceZ.mono fun _ hx _ => hx) (hTraceR.mono fun _ hx _ => hx)
  have hYm : Measurable Y := (Lp.stronglyMeasurable Y).measurable
  have hLower := actual_round_detector_lower_borel hn hl ha hc h hg hG hYm hψm hψB μ ε hμ hDom
  have hBad : MeasurableSet {x | ψ x ≠ 1 ∨ a < ‖Y x‖} :=
    (measurableSet_eq_fun hψm measurable_const).compl.union (measurableSet_lt measurable_const hYm.norm)
  have hLoss := heatObservationLaw_apply_lintegral hn μ hμ hl hBad
  change _ ≤
    (∫ x,ψ x*LinearMap.trace ℝ (Amb n) ((fderiv ℝ (radialDetector a) (Y x)).comp (S x)).toLinearMap ∂round n)+
      c*(∫⁻ y,∫⁻ x in {x | ψ x ≠ 1 ∨ a < ‖Y x‖},ENNReal.ofReal (kernel n l y x) ∂round n ∂μ).toReal+
      ε.real univ+∫ y,max (-g y) 0 ∂weighted ρ at hLower
  rw [← hLoss] at hLower
  exact hLower.trans (by gcongr; exact le_rfl)

end YauGap.Recovery
