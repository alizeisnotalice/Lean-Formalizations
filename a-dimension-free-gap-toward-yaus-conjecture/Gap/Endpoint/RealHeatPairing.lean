module

public import Gap.Endpoint.PhaseMarker
public import Gap.Endpoint.ActualRoundHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Function
open scoped ContDiff InnerProductSpace

/-- The real expression preceding the substitution of the two phase
components into the heat pairing. The three integrability inputs refer to
the actual two cosine and sine product terms and the diagonal term. -/
theorem real_heat_marker_pairing {Ω : Type*} [MeasurableSpace Ω]
    (vol τ : Measure Ω) [SFinite vol] [SFinite τ]
    (K : Ω → Ω → ℝ) (u marker amplitude : Ω → ℝ) (frequency : ℝ)
    (hMarkov : ∀ᵐ y ∂τ, ∫ x, K x y ∂vol = 1)
    (hcos : Integrable
      (fun p : Ω × Ω => marker p.1 * Real.cos (frequency * amplitude p.1) *
        (K p.1 p.2 * u p.2 * Real.cos (frequency * amplitude p.2))) (vol.prod τ))
    (hsin : Integrable
      (fun p : Ω × Ω => marker p.1 * Real.sin (frequency * amplitude p.1) *
        (K p.1 p.2 * u p.2 * Real.sin (frequency * amplitude p.2))) (vol.prod τ))
    (hdiag : Integrable
      (fun p : Ω × Ω => u p.1 * marker p.1 * K p.2 p.1) (τ.prod vol)) :
    (∫ y, u y * marker y ∂τ) -
      ((∫ x, marker x * Real.cos (frequency * amplitude x) *
        (∫ y, K x y * u y * Real.cos (frequency * amplitude y) ∂τ) ∂vol) +
       (∫ x, marker x * Real.sin (frequency * amplitude x) *
        (∫ y, K x y * u y * Real.sin (frequency * amplitude y) ∂τ) ∂vol)) =
      ∫ y, ∫ x, K x y * markerPhase (u y) (marker y) (marker x) frequency
        (amplitude x - amplitude y) ∂vol ∂τ := by
  let cosTerm := fun p : Ω × Ω => marker p.1 * Real.cos (frequency * amplitude p.1) *
    (K p.1 p.2 * u p.2 * Real.cos (frequency * amplitude p.2))
  let sinTerm := fun p : Ω × Ω => marker p.1 * Real.sin (frequency * amplitude p.1) *
    (K p.1 p.2 * u p.2 * Real.sin (frequency * amplitude p.2))
  let diag := fun p : Ω × Ω => u p.1 * marker p.1 * K p.2 p.1
  let cosDef := fun p : Ω × Ω => K p.1 p.2 * u p.2 * marker p.1 *
    Real.cos (frequency * (amplitude p.1 - amplitude p.2))
  have hTerm (p : Ω × Ω) : cosTerm p + sinTerm p = cosDef p := by
    simp only [cosTerm, sinTerm, cosDef, mul_sub, Real.cos_sub]
    ring
  have hDef : Integrable cosDef (vol.prod τ) := by
    apply (hcos.add hsin).congr
    exact Filter.Eventually.of_forall hTerm
  have hLhsCos (x : Ω) :
      marker x * Real.cos (frequency * amplitude x) *
          (∫ y, K x y * u y * Real.cos (frequency * amplitude y) ∂τ) =
        ∫ y, cosTerm (x, y) ∂τ :=
    (integral_const_mul (marker x * Real.cos (frequency * amplitude x)) _).symm
  have hLhsSin (x : Ω) :
      marker x * Real.sin (frequency * amplitude x) *
          (∫ y, K x y * u y * Real.sin (frequency * amplitude y) ∂τ) =
        ∫ y, sinTerm (x, y) ∂τ :=
    (integral_const_mul (marker x * Real.sin (frequency * amplitude x)) _).symm
  simp_rw [hLhsCos, hLhsSin]
  have hcos' : Integrable cosTerm (vol.prod τ) := hcos
  have hsin' : Integrable sinTerm (vol.prod τ) := hsin
  rw [← integral_integral_add hcos' hsin']
  simp_rw [hTerm]
  rw [integral_integral_swap (f := fun x y => cosDef (x, y)) hDef]
  have hDiagInt : (fun y => ∫ x, diag (y, x) ∂vol) =ᵐ[τ] fun y => u y * marker y := by
    filter_upwards [hMarkov] with y hy
    rw [show (∫ x, diag (y, x) ∂vol) = (∫ x, (u y * marker y) * K x y ∂vol) by rfl,
      integral_const_mul, hy, mul_one]
  rw [← integral_congr_ae hDiagInt]
  have hdiag' : Integrable diag (τ.prod vol) := hdiag
  have hswap : Integrable (fun p : Ω × Ω => cosDef (p.2, p.1)) (τ.prod vol) := hDef.swap
  rw [← integral_integral_sub hdiag' hswap]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [diag, cosDef, markerPhase]
  ring

private theorem round_heat_component_pairing {n : ℕ} (hn : 0 < n)
    {L marker source : Amb n → ℝ} {s : ℝ}
    (hL : ContDiff ℝ ∞ L) (hMarker : ContDiff ℝ ∞ marker)
    (hEquation : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → -s * lapS L x = source x) :
    s * (∫ x, ⟪gradS L x, gradS marker x⟫_ℝ ∂round n) =
      ∫ x, marker x * source x ∂round n := by
  rw [Geometry.round_green hn hL hMarker, ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  change s * -(marker x * lapS L x) = marker x * source x
  linear_combination (marker x) * hEquation x hx

/-- The real and imaginary parts of the regularized phase against its
displaced source, paired by the actual round Green identity. The two scalar
Poisson equations are the real and imaginary components of
`s D L_h = (1 - P_{ht})(ρg)`. -/
theorem round_oscillatory_heat_pairing {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (hPair : SmoothPair ρ A)
    (K : Amb n → Amb n → ℝ) (u marker amplitude Lreal Limag : Amb n → ℝ)
    (frequency s : ℝ)
    (hu : ContDiff ℝ ∞ u) (hm : ContDiff ℝ ∞ marker) (ha : ContDiff ℝ ∞ amplitude)
    (hLreal : ContDiff ℝ ∞ Lreal) (hLimag : ContDiff ℝ ∞ Limag)
    (hMarkov : ∀ᵐ y ∂weighted ρ, ∫ x, K x y ∂round n = 1)
    (hcos : Integrable
      (fun p : Amb n × Amb n => marker p.1 * Real.cos (frequency * amplitude p.1) *
        (K p.1 p.2 * u p.2 * Real.cos (frequency * amplitude p.2)))
      ((round n).prod (weighted ρ)))
    (hsin : Integrable
      (fun p : Amb n × Amb n => marker p.1 * Real.sin (frequency * amplitude p.1) *
        (K p.1 p.2 * u p.2 * Real.sin (frequency * amplitude p.2)))
      ((round n).prod (weighted ρ)))
    (hdiag : Integrable (fun p : Amb n × Amb n => u p.1 * marker p.1 * K p.2 p.1)
      ((weighted ρ).prod (round n)))
    (hEquationReal : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      -s * lapS Lreal x = ρ x * (u x * Real.cos (frequency * amplitude x)) -
        ∫ y, K x y * u y * Real.cos (frequency * amplitude y) ∂weighted ρ)
    (hEquationImag : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      -s * lapS Limag x = ρ x * (u x * Real.sin (frequency * amplitude x)) -
        ∫ y, K x y * u y * Real.sin (frequency * amplitude y) ∂weighted ρ) :
    let Hreal := fun x => marker x * Real.cos (frequency * amplitude x)
    let Himag := fun x => marker x * Real.sin (frequency * amplitude x)
    s * ((∫ x, ⟪gradS Lreal x, gradS Hreal x⟫_ℝ ∂round n) +
      ∫ x, ⟪gradS Limag x, gradS Himag x⟫_ℝ ∂round n) =
      ∫ y, ∫ x, K x y * markerPhase (u y) (marker y) (marker x) frequency
        (amplitude x - amplitude y) ∂round n ∂weighted ρ := by
  let τ := weighted ρ
  let hτ : IsProbabilityMeasure τ := hPair.2.2.1.1
  let cosine := fun x => Real.cos (frequency * amplitude x)
  let sine := fun x => Real.sin (frequency * amplitude x)
  let Hreal := fun x => marker x * cosine x
  let Himag := fun x => marker x * sine x
  let sourceReal := fun x => ρ x * (u x * cosine x) - ∫ y, K x y * u y * cosine y ∂τ
  let sourceImag := fun x => ρ x * (u x * sine x) - ∫ y, K x y * u y * sine y ∂τ
  have hScaled : ContDiff ℝ ∞ (fun x => frequency * amplitude x) := contDiff_const.mul ha
  have hc : ContDiff ℝ ∞ cosine := Real.contDiff_cos.comp hScaled
  have hsn : ContDiff ℝ ∞ sine := Real.contDiff_sin.comp hScaled
  have hR : ContDiff ℝ ∞ Hreal := hm.mul hc
  have hI : ContDiff ℝ ∞ Himag := hm.mul hsn
  have hReal := round_heat_component_pairing hn hLreal hR
    (source := sourceReal) hEquationReal
  have hImag := round_heat_component_pairing hn hLimag hI
    (source := sourceImag) hEquationImag
  have hCosProduct : Integrable
      (fun p : Amb n × Amb n => Hreal p.1 * (K p.1 p.2 * u p.2 * cosine p.2))
      ((round n).prod τ) := hcos
  have hSinProduct : Integrable
      (fun p : Amb n × Amb n => Himag p.1 * (K p.1 p.2 * u p.2 * sine p.2))
      ((round n).prod τ) := hsin
  change s * ((∫ x, ⟪gradS Lreal x, gradS Hreal x⟫_ℝ ∂round n) +
      ∫ x, ⟪gradS Limag x, gradS Himag x⟫_ℝ ∂round n) = _
  rw [mul_add, hReal, hImag]
  have hSourceR (x : Amb n) : Hreal x * sourceReal x =
      Hreal x * (ρ x * (u x * cosine x)) - Hreal x * (∫ y, K x y * u y * cosine y ∂τ) :=
    mul_sub ..
  have hSourceI (x : Amb n) : Himag x * sourceImag x =
      Himag x * (ρ x * (u x * sine x)) - Himag x * (∫ y, K x y * u y * sine y ∂τ) :=
    mul_sub ..
  simp_rw [hSourceR, hSourceI]
  have hRound := Geometry.isotropic_round_stress hn
  have hDirectR : Integrable (fun x => Hreal x * (ρ x * (u x * cosine x))) (round n) :=
    hRound.integrable (hR.continuous.mul (hPair.1.continuous.mul (hu.continuous.mul hc.continuous)))
  have hDirectI : Integrable (fun x => Himag x * (ρ x * (u x * sine x))) (round n) :=
    hRound.integrable (hI.continuous.mul (hPair.1.continuous.mul (hu.continuous.mul hsn.continuous)))
  have hHeatR : Integrable (fun x => Hreal x * (∫ y, K x y * u y * cosine y ∂τ)) (round n) := by
    apply hCosProduct.integral_prod_left.congr
    exact Filter.Eventually.of_forall fun x => integral_const_mul (Hreal x) _
  have hHeatI : Integrable (fun x => Himag x * (∫ y, K x y * u y * sine y ∂τ)) (round n) := by
    apply hSinProduct.integral_prod_left.congr
    exact Filter.Eventually.of_forall fun x => integral_const_mul (Himag x) _
  rw [integral_sub hDirectR hHeatR, integral_sub hDirectI hHeatI]
  rw [sub_add_sub_comm, ← integral_add hDirectR hDirectI]
  have htrig (x : Amb n) : Hreal x * (ρ x * (u x * cosine x)) +
      Himag x * (ρ x * (u x * sine x)) = ρ x * (u x * marker x) := by
    have hSq : cosine x ^ 2 + sine x ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    change marker x * cosine x * (ρ x * (u x * cosine x)) +
      marker x * sine x * (ρ x * (u x * sine x)) = _
    linear_combination (ρ x * u x * marker x) * hSq
  simp_rw [htrig]
  rw [← Geometry.weighted_integral_eq_mul hPair]
  exact real_heat_marker_pairing (round n) τ K u marker amplitude frequency hMarkov hcos hsin hdiag

/-- Continuous two-point integrands are integrable against the product
of finite laws carried by the physical sphere. -/
theorem integrable_round_product {n : ℕ} (μ ν : Measure (Amb n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n)
    {F : Amb n × Amb n → ℝ} (hF : Continuous F) :
    Integrable F (μ.prod ν) := by
  let S : Set (Amb n) := Metric.sphere 0 (Real.sqrt n)
  have hs : IsCompact S := isCompact_sphere _ _
  have hμS : ∀ᵐ x ∂μ, x ∈ S := by simpa [S, Metric.mem_sphere] using hμ
  have hνS : ∀ᵐ y ∂ν, y ∈ S := by simpa [S, Metric.mem_sphere] using hν
  have hp : ∀ᵐ p ∂μ.prod ν, p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hs.isClosed.measurableSet.prod hs.isClosed.measurableSet)).2
      (hμS.mono fun _ hx => hνS.mono fun _ hy => ⟨hx,hy⟩)
  have hi := hF.continuousOn.integrableOn_compact (μ := μ.prod ν) (hs.prod hs)
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hp] using hi

set_option maxHeartbeats 500000 in
/-- Exact real heat pairing in §10 with the constructed round kernel.
The Poisson equations are the equations of the two components of the
phase resolvent. Markov normalization and the integrability of the
two-point terms follow from the actual kernel. -/
theorem actual_round_oscillatory_heat_pairing {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (hPair : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) (u marker amplitude Lreal Limag : Amb n → ℝ)
    (frequency s : ℝ)
    (hu : ContDiff ℝ ∞ u) (hm : ContDiff ℝ ∞ marker) (ha : ContDiff ℝ ∞ amplitude)
    (hLreal : ContDiff ℝ ∞ Lreal) (hLimag : ContDiff ℝ ∞ Limag)
    (hEquationReal : ∀ x, ‖x‖ = Real.sqrt n →
      -s * lapS Lreal x = ρ x * (u x * Real.cos (frequency * amplitude x)) -
        ∫ y, Heat.kernel n t x y * u y * Real.cos (frequency * amplitude y) ∂weighted ρ)
    (hEquationImag : ∀ x, ‖x‖ = Real.sqrt n →
      -s * lapS Limag x = ρ x * (u x * Real.sin (frequency * amplitude x)) -
        ∫ y, Heat.kernel n t x y * u y * Real.sin (frequency * amplitude y) ∂weighted ρ) :
    let Hreal := fun x => marker x * Real.cos (frequency * amplitude x)
    let Himag := fun x => marker x * Real.sin (frequency * amplitude x)
    s * ((∫ x, ⟪gradS Lreal x, gradS Hreal x⟫_ℝ ∂round n) +
      ∫ x, ⟪gradS Limag x, gradS Himag x⟫_ℝ ∂round n) =
      ∫ y, ∫ x, Heat.kernel n t x y * markerPhase (u y) (marker y) (marker x) frequency
        (amplitude x - amplitude y) ∂round n ∂weighted ρ := by
  let _ : IsProbabilityMeasure (weighted ρ) := hPair.2.2.1.1
  have hτ := hPair.2.2.1.2.1
  have hk := (Heat.kernel_smooth hn ht).continuous
  have hc := Real.continuous_cos.comp (ha.continuous.const_mul frequency)
  have hsin := Real.continuous_sin.comp (ha.continuous.const_mul frequency)
  refine round_oscillatory_heat_pairing hn hPair (Heat.kernel n t)
    u marker amplitude Lreal Limag frequency s hu hm ha hLreal hLimag ?_ ?_ ?_ ?_
    hEquationReal hEquationImag
  · filter_upwards [hτ] with y hy
    simp_rw [Heat.kernel_symm t _ y]
    exact Heat.kernel_mass hn ht hy
  · apply integrable_round_product (round n) (weighted ρ) (round_support n) hτ
    exact ((hm.continuous.comp continuous_fst).mul (hc.comp continuous_fst)).mul
      ((hk.mul (hu.continuous.comp continuous_snd)).mul (hc.comp continuous_snd))
  · apply integrable_round_product (round n) (weighted ρ) (round_support n) hτ
    exact ((hm.continuous.comp continuous_fst).mul (hsin.comp continuous_fst)).mul
      ((hk.mul (hu.continuous.comp continuous_snd)).mul (hsin.comp continuous_snd))
  · have hkSwap : Continuous (fun p : Amb n × Amb n => Heat.kernel n t p.2 p.1) := by
      rw [show (fun p : Amb n × Amb n => Heat.kernel n t p.2 p.1) =
        (fun p : Amb n × Amb n => Heat.kernel n t p.1 p.2) from
        funext fun p => Heat.kernel_symm t p.2 p.1]
      exact hk
    have hdiag : Continuous (fun p : Amb n × Amb n => u p.1 * marker p.1 * Heat.kernel n t p.2 p.1) :=
      ((hu.continuous.mul hm.continuous).comp continuous_fst).mul hkSwap
    exact integrable_round_product (weighted ρ) (round n) hτ (round_support n) hdiag

end YauGap.Endpoint
