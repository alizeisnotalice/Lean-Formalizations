module

public import Gap.Recovery.DetectorBufferedCutoff
public import Gap.Recovery.RecoveryPrimitiveFamily

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ}

set_option maxHeartbeats 900000 in
theorem heatObservationLaw_apply_lintegral (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) {l : ℝ} (hl : 0 < l)
    {B : Set (Amb n)} (hB : MeasurableSet B) :
    heatObservationLaw μ l B = ∫⁻ y,∫⁻ x in B, ENNReal.ofReal (kernel n l y x) ∂round n ∂μ := by
  let F : Amb n → ℝ := B.indicator (fun _ => 1)
  let ν := heatObservationLaw μ l
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hl
  have hF : Measurable F := measurable_const.indicator hB
  have hF₀ (x : Amb n) : 0 ≤ F x := by by_cases h : x ∈ B <;> simp [F,h]
  have hF₁ (x : Amb n) : F x ≤ 1 := by by_cases h : x ∈ B <;> simp [F,h]
  let H := observedPairProfile μ l (fun _ => F) 1
  have hEq := heatObservationLaw_integral_bounded hn μ hμ hl hF
    (B := 1) (fun x _ => by rw [abs_of_nonneg (hF₀ x)]; exact hF₁ x)
  have hEqH : (∫ x,F x ∂ν) = H := by
    simpa only [ν,H,observedPairProfile,pairHeat,one_mul] using hEq
  have hL : (∫ x,F x ∂ν) = ν.real B := by
    change (∫ x,B.indicator (fun _ : Amb n => (1:ℝ)) x ∂ν) = _
    rw [integral_indicator_const _ hB,smul_eq_mul,mul_one]
  have hM : Measurable (pairHeat n l (fun _ => F) 1) :=
    (pairHeat_measurable n l (F := fun _ => F) (hF.comp measurable_snd)).comp
      (measurable_const.prodMk measurable_id)
  have hA : ∀ᵐ y ∂μ, 0 ≤ pairHeat n l (fun _ => F) 1 y ∧ pairHeat n l (fun _ => F) 1 y ≤ 1 := by
    filter_upwards [hμ] with y hy
    have hl' : 0 < (1:ℝ)*l := by simpa only [one_mul] using hl
    refine ⟨integral_nonneg_of_ae ((round_support n).mono fun x hx => ?_),?_⟩
    · exact mul_nonneg (kernel_positive hn hl' hy hx).le (hF₀ x)
    · exact (le_abs_self _).trans (pairHeat_abs_le hn hl' hy (F := fun _ => F) (hF.comp measurable_snd)
        (fun x _ => by rw [abs_of_nonneg (hF₀ x)]; exact hF₁ x))
  have hI : Integrable (pairHeat n l (fun _ => F) 1) μ := Integrable.of_bound hM.aestronglyMeasurable 1
    (hA.mono fun _ hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  have hLI : (∫⁻ y,ENNReal.ofReal (pairHeat n l (fun _ => F) 1 y) ∂μ) = ENNReal.ofReal H :=
    (ofReal_integral_eq_lintegral_ofReal hI (hA.mono fun _ hy => hy.1)).symm
  change ν B = _
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν B)]
  change ENNReal.ofReal (ν.real B) = _
  rw [← hL,hEqH,← hLI]
  apply lintegral_congr_ae
  filter_upwards [hμ] with y hy
  have hFI : Integrable F (round n) :=
    (bounded_round_measurable_toLp hF (B := 1) (fun x _ => by rw [abs_of_nonneg (hF₀ x)]; exact hF₁ x)).integrable
      (by norm_num)
  have hH := integrable_heatKernel_times hFI hn hl y
  unfold pairHeat
  rw [one_mul,ofReal_integral_eq_lintegral_ofReal hH ((round_support n).mono fun x hx =>
    mul_nonneg (kernel_positive hn hl hy hx).le (hF₀ x)), ← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B <;> simp [F,hx]

/-- True one-row recovery detector with a buffered cutoff and the
canonical primitive. The short-time exceptional set retains the
paper's square-root time scaling. -/
theorem actual_buffered_charge_detection (hn : 0 < n) {ρ : Amb n → ℝ}
    {A : Amb n → End n} (hPair : SmoothPair ρ A)
    {f b g ψ : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ)
    {s t r γ c : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hγ : 0 < γ) (hc : 0 ≤ c)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS f x)
    (hLocal : ∀ x, ‖x‖ = Real.sqrt n → ψ x ≠ 0 → b x = g x)
    (μ ε : Measure (Amb n)) [IsFiniteMeasure μ] [IsFiniteMeasure ε]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    (hDom : ENNReal.ofReal c • μ ≤
      (weighted ρ).withDensity (fun y => ENNReal.ofReal (max (g y) 0)) + ε) :
    let U := s⁻¹ • recoveryHeatPrimitive hn (fun y => ρ y*g y) (r*t)
    let Z := correctedTensor ρ A s f b
    let R := correctedTensor ρ A s U g -
      tensorRotationHeat hn (Real.toNNReal (r*t)) (normalChargeTensor ρ A g)
    let ν := heatObservationLaw μ (r*t)
    let χ := detectorBufferedCutoff 2 ψ
    c*μ.real univ ≤
      (2*s*γ/Real.sqrt t)*(∫ x,‖gradS χ x‖ ∂round n) +
      (∫ x,χ x*(‖Z x‖+‖R x‖) ∂round n) +
      c*ν.real {x | χ x ≠ 1} + c*ν.real {x | γ < Real.sqrt t*‖gradS (f-U) x‖} +
      ε.real univ + ∫ y,max (-g y) 0 ∂weighted ρ := by
  let χ := detectorBufferedCutoff 2 ψ
  let a := γ/Real.sqrt t
  let F := fun y => ρ y*g y
  let l := r*t
  let U := s⁻¹ • recoveryHeatPrimitive hn F l
  let Z := correctedTensor ρ A s f b
  let S := tensorRotationHeat hn (Real.toNNReal l) (normalChargeTensor ρ A g)
  let R := correctedTensor ρ A s U g-S
  let ν := heatObservationLaw μ l
  have hl := mul_pos hr ht
  have ha := div_pos hγ (Real.sqrt_pos.2 ht)
  have hχ := detectorBufferedCutoff_smooth 2 hψ
  have hF : ContDiff ℝ ∞ F := hPair.1.mul hg
  have hU : ContDiff ℝ ∞ U := (recoveryHeatPrimitive_smooth hn hF l).const_smul s⁻¹
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hl
  have hL (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hχx : χ x ≠ 0) : b x = g x := by
    apply hLocal x hx
    intro h
    apply hχx
    exact detectorBufferedCutoff_zero (by rw [h]; norm_num)
  obtain ⟨G,hG,hGRep,hGineq⟩ := actual_charge_detection_balance hn hPair hf hb hg hχ
    (fun x _ => detectorBufferedCutoff_bounds 2 ψ x) hs hl ha hc hCharge hL μ ε hμ hDom
  have hGU (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : G x = U x := by
    rw [hGRep x hx]
    change _ = s⁻¹*recoveryHeatPrimitive hn F l x
    rw [recoveryHeatPrimitive_value hn hF.continuous hl hx]
  have hGr (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : gradS (f-G) x = gradS (f-U) x :=
    gradS_eqOn_round hn (hf.sub hG) (hf.sub hU) (fun y hy => congrArg (f y - ·) (hGU y hy)) hx
  have hR (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      correctedTensor ρ A s G g x-S x = R x := by
    unfold correctedTensor R
    rw [hessS_eqOn_round hn hG hU hGU hx]
    rfl
  let Bad := {x : Amb n | χ x ≠ 1 ∨ a < ‖gradS (f-G) x‖}
  let C := {x : Amb n | χ x ≠ 1}
  let P := {x : Amb n | γ < Real.sqrt t*‖gradS (f-U) x‖}
  have hBad : MeasurableSet Bad :=
    ((measurableSet_eq_fun hχ.continuous.measurable measurable_const).compl).union
      (measurableSet_lt measurable_const (contDiff_gradS (hf.sub hG)).continuous.norm.measurable)
  have hE : (∫ x,χ x*(‖Z x‖+‖correctedTensor ρ A s G g x-S x‖) ∂round n) =
      ∫ x,χ x*(‖Z x‖+‖R x‖) ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [hR x hx]
  have hBadLe : ν.real Bad ≤ ν.real C+ν.real P := by
    refine (ENNReal.toReal_mono (measure_ne_top ν (C∪P)) (measure_mono_ae ?_)).trans
      (measureReal_union_le _ _)
    filter_upwards [heatObservationLaw_support μ l] with x hx hb
    change χ x ≠ 1 ∨ a < ‖gradS (f-G) x‖ at hb
    change χ x ≠ 1 ∨ γ < Real.sqrt t*‖gradS (f-U) x‖
    exact hb.imp_right (fun hz => by
      unfold a at hz
      rw [hGr x hx,div_lt_iff₀ (Real.sqrt_pos.2 ht),mul_comm] at hz
      exact hz)
  change c*μ.real univ ≤ 2*s*a*(∫ x,‖gradS χ x‖ ∂round n) +
    (∫ x,χ x*(‖Z x‖+‖correctedTensor ρ A s G g x-S x‖) ∂round n) +
    c*(∫⁻ y,∫⁻ x in Bad, ENNReal.ofReal (kernel n l y x) ∂round n ∂μ).toReal +
    ε.real univ+∫ y,max (-g y) 0 ∂weighted ρ at hGineq
  rw [hE,← heatObservationLaw_apply_lintegral hn μ hμ hl hBad] at hGineq
  have hCost := mul_le_mul_of_nonneg_left hBadLe hc
  change _ ≤ (2*s*γ/Real.sqrt t)*(∫ x,‖gradS χ x‖ ∂round n) +
    (∫ x,χ x*(‖Z x‖+‖R x‖) ∂round n) + c*ν.real C+c*ν.real P+
    ε.real univ+∫ y,max (-g y) 0 ∂weighted ρ
  have hA : 2*s*a = 2*s*γ/Real.sqrt t := by unfold a; ring
  rw [hA] at hGineq
  change _ ≤ _ + _ + c*ν.real Bad+_+_ at hGineq
  linarith only [hGineq,hCost]

end YauGap.Recovery
