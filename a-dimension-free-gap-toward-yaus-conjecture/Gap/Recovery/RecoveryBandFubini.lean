module

public import Gap.Recovery.HeatPairObservation
public import Gap.Recovery.RecoveryBandError

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- The total amplitude-restricted mass of (M:24), written relative
to probability area using the physical density of the stress. -/
def recoveryAmplitudeDensity (f ρ b : Amb n → ℝ) (s c C : ℝ) (x : Amb n) : ℝ≥0∞ :=
  ENNReal.ofReal (s*displacementRangeError f ρ b s c C x)

theorem displacementRangeError_measurable {f ρ b : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hρ : Continuous ρ) (hb : Continuous b) (s c C : ℝ) :
    Measurable (displacementRangeError f ρ b s c C) := by
  unfold displacementRangeError
  exact Measurable.ite (measurableSet_Icc.preimage hf.continuous.measurable)
    (((contDiff_gradS hf).continuous.norm.pow 2).measurable.add
      ((hρ.mul hb).abs.measurable.div_const _)) measurable_const

theorem displacementRangeError_nonneg (f ρ b : Amb n → ℝ) {s : ℝ}
    (hs : 0 < s) (c C : ℝ) (x : Amb n) :
    0 ≤ displacementRangeError f ρ b s c C x := by
  unfold displacementRangeError
  split_ifs
  · exact add_nonneg (sq_nonneg _) (div_nonneg (abs_nonneg _) hs.le)
  · exact le_rfl

/-- Tonelli converts the actual two-measure band cost in (M:24)
to the corresponding area density. -/
theorem recoveryAmplitudeDensity_lintegral {f ρ b : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hρ : Continuous ρ) (hb : Continuous b)
    (hρ₀ : ∀ᵐ x ∂round n, 0 ≤ ρ x) {s : ℝ} (hs : 0 < s) (c C : ℝ)
    {D : Amb n → ℝ≥0∞} (hD : Measurable D) :
    let B := {x | f x ∈ Icc (c/2) (2*C)}
    (∫⁻ x, D x*recoveryAmplitudeDensity f ρ b s c C x ∂round n) =
      (∫⁻ x in B, D x*ENNReal.ofReal (s*‖gradS f x‖^2) ∂round n) +
      ∫⁻ x in B, D x*ENNReal.ofReal |b x| ∂weighted ρ := by
  let B := {x | f x ∈ Icc (c/2) (2*C)}
  have hB : MeasurableSet B := measurableSet_Icc.preimage hf.continuous.measurable
  dsimp only
  have hJ : Measurable (B.indicator (fun x => D x*ENNReal.ofReal |b x|)) :=
    (hD.mul hb.abs.measurable.ennreal_ofReal).indicator hB
  have hG : Measurable (B.indicator (fun x => D x*ENNReal.ofReal (s*‖gradS f x‖^2))) :=
    (hD.mul (((contDiff_gradS hf).continuous.norm.pow 2).measurable.const_mul s).ennreal_ofReal).indicator hB
  rw [← lintegral_indicator hB, ← lintegral_indicator hB, weighted,
    lintegral_withDensity_eq_lintegral_mul (round n) hρ.measurable.ennreal_ofReal hJ,
    ← lintegral_add_left hG]
  apply lintegral_congr_ae
  filter_upwards [hρ₀] with x hρx
  by_cases hx : x ∈ B
  · have hbx : |ρ x*b x| = ρ x*|b x| := by rw [abs_mul,abs_of_nonneg hρx]
    have he : s*(‖gradS f x‖^2+|ρ x*b x|/s) = s*‖gradS f x‖^2+ρ x*|b x| := by
      rw [hbx]
      field_simp
    have hx' : f x ∈ Icc (c/2) (2*C) := hx
    simp only [recoveryAmplitudeDensity,displacementRangeError,hx',ite_true,
      Pi.mul_apply,indicator_of_mem hx,he,ENNReal.ofReal_add
        (mul_nonneg hs.le (sq_nonneg _)) (mul_nonneg hρx (abs_nonneg _)),
      ENNReal.ofReal_mul hρx,mul_add]
    ac_rfl
  · have hx' : f x ∉ Icc (c/2) (2*C) := hx
    simp [recoveryAmplitudeDensity,displacementRangeError,hx',indicator_of_notMem hx]

/-- The actual range error in (M:30) is the forward heat of the
starting law paired against the physical amplitude-restricted mass.
The equality makes no assumption on a density of the starting law. -/
theorem recoveryRangeError_forward (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {f ρ b : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hρ : Continuous ρ) (hb : Continuous b)
    {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (c C : ℝ) :
    ENNReal.ofReal (t*(∫ y, pairHeat n t (fun _ => displacementRangeError f ρ b s c C) r y ∂μ)) =
      ∫⁻ x, ENNReal.ofReal ((t/s)*(∫ y,kernel n (r*t) y x ∂μ)) *
        recoveryAmplitudeDensity f ρ b s c C x ∂round n := by
  let F := displacementRangeError f ρ b s c C
  let D := fun x => ∫ y,kernel n (r*t) y x ∂μ
  let ν := heatObservationLaw μ (r*t)
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ (mul_pos hr ht)
  have hν := heatObservationLaw_support μ (r*t)
  have hF : Measurable F := displacementRangeError_measurable hf hρ hb s c C
  have hF₀ : ∀ x, 0 ≤ F x := displacementRangeError_nonneg f ρ b hs c C
  let P := fun x => ‖gradS f x‖ ^ 2 + |ρ x * b x|/s
  have hP : Continuous P := ((contDiff_gradS hf).continuous.norm.pow 2).add ((hρ.mul hb).abs.div_const _)
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Amb n) _).exists_bound_of_continuousOn hP.continuousOn
  have hBF (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |F x| ≤ max B 0 := by
    dsimp only [F,displacementRangeError]
    split_ifs
    · exact (hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_left _ _)
    · simpa only [abs_zero] using le_max_right B (0:ℝ)
  have hI : Integrable (fun x => t*F x) ν := Integrable.of_bound
    (hF.const_mul t).aestronglyMeasurable (t*max B 0) (hν.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hBF x hx) ht.le)
  have hD : Measurable D := ((kernel_smooth hn (mul_pos hr ht)).continuous.measurable.stronglyMeasurable.integral_prod_left').measurable
  have hD₀ : ∀ᵐ x ∂round n, 0 ≤ D x := (round_support n).mono fun x hx =>
    integral_nonneg_of_ae (hμ.mono fun y hy => (kernel_positive hn (mul_pos hr ht) hy hx).le)
  have hEq := heatObservationLaw_integral_bounded hn μ hμ (mul_pos hr ht) hF hBF
  change (∫ x,F x ∂ν) = ∫ y,pairHeat n t (fun _ => F) r y ∂μ at hEq
  rw [← hEq,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun x => mul_nonneg ht.le (hF₀ x))]
  change (∫⁻ x, ENNReal.ofReal (t*F x)
    ∂(round n).withDensity (fun x => ENNReal.ofReal (D x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD.ennreal_ofReal
    (hF.const_mul t).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hD₀] with x hDx
  change ENNReal.ofReal (D x)*ENNReal.ofReal (t*F x) =
    ENNReal.ofReal ((t/s)*D x)*ENNReal.ofReal (s*F x)
  rw [← ENNReal.ofReal_mul hDx, ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg ht.le hs.le) hDx)]
  congr 1
  field_simp

end YauGap.Recovery
