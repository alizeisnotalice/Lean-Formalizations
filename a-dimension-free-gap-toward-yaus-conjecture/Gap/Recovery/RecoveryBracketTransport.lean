module

public import Gap.Recovery.RecoveryShortTimeBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryBracketTransportMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryBracketTransportBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩

namespace RecoveryGradientList

theorem observeHeat_measurable {F : Sample n ι → Amb n ⊗[ℝ] Amb n}
    (hF : Measurable F) : Measurable (observeHeat F) := by
  let G := fun w : Sample n ι × Amb n =>
    kernel n (w.1.2.2.1*w.1.2.1) w.1.2.2.2 w.2 • F (w.1.1,w.1.2.1,w.1.2.2.1,w.2)
  have hG : Measurable G :=
    ((measurable_round_kernel n).comp
      ((measurable_fst.snd.snd.fst.mul measurable_fst.snd.fst).prodMk
        (measurable_fst.snd.snd.snd.prodMk measurable_snd))).smul
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        (measurable_fst.snd.snd.fst.prodMk measurable_snd))))
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

/-- For the actual bracket observations, the second heat replaces the
one-observation law by the two-observation law. Both integrate the same
rowwise field at the same physical time and fraction. -/
theorem observationLaw_heat_norm_le (hn : 0 < n) (L : RecoveryGradientList n ι)
    {h : ℝ} (hh : 0 < h)
    {F : Sample n ι → Amb n ⊗[ℝ] Amb n} (hF : Measurable F)
    (hc : ∀ i t r, Continuous (fun x => F (i,t,r,x)))
    (hInt : Integrable (fun p => ‖F p‖) (L.observationLaw h 2)) :
    Integrable (fun p => ‖observeHeat F p‖) (L.observationLaw h 1) ∧
    (∫ p,‖observeHeat F p‖ ∂L.observationLaw h 1) ≤ ∫ p,‖F p‖ ∂L.observationLaw h 2 := by
  let ν := recoveryAverageLaw h
  have hν : ∀ᵐ r ∂ν, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hZ := observeHeat_measurable hF
  have hE : (∫⁻ p, ENNReal.ofReal ‖observeHeat F p‖ ∂L.observationLaw h 1) ≤
      ∫⁻ p, ENNReal.ofReal ‖F p‖ ∂L.observationLaw h 2 := by
    rw [L.observationLaw_lintegral h 1 hZ.norm.ennreal_ofReal,L.observationLaw_lintegral h 2 hF.norm.ennreal_ofReal]
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [logTime_ae_pos L.T] with t ht
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    apply lintegral_mono_ae
    filter_upwards [hν] with r hr
    let q := r*t
    have hq := mul_pos (hh.trans hr.1) ht
    let F₀ := fun x => F (i,t,r,x)
    let M := heatObservationLaw (L.patch i t) q
    let N := heatObservationLaw (L.patch i t) (q+q)
    have hμ := L.patch_support i t
    let _ : IsFiniteMeasure M := heatObservationLaw_finite hn (L.patch i t) hμ hq
    let _ : IsFiniteMeasure N := heatObservationLaw_finite hn (L.patch i t) hμ (add_pos hq hq)
    rw [one_mul,show 2*r*t=q+q by unfold q; ring]
    change (∫⁻ x, ENNReal.ofReal ‖fixedSpaceHeat n q F₀ x‖ ∂M) ≤ ∫⁻ x, ENNReal.ofReal ‖F₀ x‖ ∂N
    have hC := hc i t r
    have hI₁ : Integrable (fun x => ‖fixedSpaceHeat n q F₀ x‖) M :=
      (memLp_roundSupport (heatObservationLaw_support (L.patch i t) q)
        (fixedSpaceHeat_continuous hn hq hC).norm).integrable (by norm_num)
    have hI₂ : Integrable (fun x => ‖F₀ x‖) N :=
      (memLp_roundSupport (heatObservationLaw_support (L.patch i t) (q+q))
        hC.norm).integrable (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hI₁ (Eventually.of_forall fun _ => norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hI₂ (Eventually.of_forall fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (fixedSpaceHeat_observed_norm_le hn (L.patch i t) hμ hq hq hC)
  have hI : Integrable (fun p => ‖observeHeat F p‖) (L.observationLaw h 1) :=
    ⟨hZ.norm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)).2
        (hE.trans_lt ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)).1 hInt.2))⟩
  refine ⟨hI,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).1
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => norm_nonneg _)]
  exact hE

/-- Integrate physical fractional heat budgets after identifying the
nonnegative cost with its rowwise area integrals. -/
theorem observationLaw_integrable_of_row_budgets (hn : 0 < n) (L : RecoveryGradientList n ι)
    {h u B : ℝ} (hh : 0 < h) (hu : 0 < u) (hB : 0 ≤ B)
    {F : Sample n ι → ℝ} (hF : Measurable F) (hF₀ : ∀ p, 0 ≤ F p)
    (hC : ∀ i t r, 0 < t → r ∈ Ioc h (2*h) → Continuous (fun x => F (i,t,r,x))) (Q : ι → ℝ → ℝ≥0∞)
    (hBudget : recoveryBracket L.indices L.weight L.T Q ≤ ENNReal.ofReal B)
    (hRow : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ r ∈ Ioc h (2*h),
      ENNReal.ofReal (∫ x,F (i,t,r,x) ∂heatObservationLaw (L.patch i t) ((u*r)*t)) ≤ Q i t) :
    Integrable F (L.observationLaw h u) ∧ (∫ p,F p ∂L.observationLaw h u) ≤ B := by
  let α := recoveryAverageLaw h
  let _ : IsProbabilityMeasure α := recoveryAverageLaw_probability hh
  have hα : ∀ᵐ r ∂α, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hE : (∫⁻ p,ENNReal.ofReal (F p) ∂L.observationLaw h u) ≤ ENNReal.ofReal B := by
    rw [L.observationLaw_lintegral h u hF.ennreal_ofReal]
    refine le_trans ?_ hBudget
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [logTime_ae_pos L.T,hRow i hi] with t ht hx
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const,IsProbabilityMeasure.measure_univ (μ := α),mul_one])
    filter_upwards [hα] with r hr
    let q := (u*r)*t
    have hq := mul_pos (mul_pos hu (hh.trans hr.1)) ht
    let μ := heatObservationLaw (L.patch i t) q
    let _ : IsFiniteMeasure μ := heatObservationLaw_finite hn (L.patch i t) (L.patch_support i t) hq
    have hI : Integrable (fun x => F (i,t,r,x)) μ :=
      (memLp_roundSupport (heatObservationLaw_support (L.patch i t) q) (hC i t r ht hr)).integrable (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => hF₀ _)]
    exact hx r hr
  have hI : Integrable F (L.observationLaw h u) :=
    ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF₀)).2
      (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,(ENNReal.ofReal_le_ofReal_iff hB).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hF₀)]

end RecoveryGradientList

end YauGap.Recovery
