module

public import Gap.Recovery.RecoveryDetectorCostMeasurable

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryDetectorLossMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryDetectorLossBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩
local instance recoveryDetectorLossWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

namespace RecoveryGradientList

def detectorCutoffBad (ψ : ι → ℝ → Amb n → ℝ) : Set (Sample n ι) :=
  {p | detectorBufferedCutoff 2 (ψ p.1 p.2.1) p.2.2.2 ≠ 1}

def detectorFieldBad (L : RecoveryGradientList n ι) (hn : 0 < n)
    (g : ι → ℝ → Amb n → ℝ) (γ : ℝ) : Set (Sample n ι) :=
  {p | γ < ‖L.shortLocalField hn g p‖}

/-- The detector losses are the literal cutoff and short-time field
event masses, plus the original two charge errors from (M:26). -/
theorem detectorLoss_lintegral (L : RecoveryGradientList n ι) (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    {g ψ : ι → ℝ → Amb n → ℝ} {ε : ι → ℝ → Measure (Amb n)} {h c : ℝ} (γ : ℝ)
    (hh : 0 < h) (hc : 0 ≤ c)
    (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hψm : ∀ i, Measurable (Function.uncurry (ψ i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hε : ∀ i, Measurable (fun t => (ε i t).real univ)) :
    (∫⁻ p,ENNReal.ofReal (L.detectorLoss hn g ψ ε c γ p) ∂L.detectorLaw h) =
      ENNReal.ofReal c*L.observationLaw h 1 (detectorCutoffBad ψ) +
      ENNReal.ofReal c*L.observationLaw h 1 (L.detectorFieldBad hn g γ) +
      recoveryBracket L.indices L.weight L.T (fun i t =>
        ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted L.ρ)) := by
  let ρ := L.ρ
  let ν := L.detectorLaw h
  let B := detectorCutoffBad ψ
  let C := L.detectorFieldBad hn g γ
  let Q := fun i t => ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted ρ)
  have hψ' : Measurable (fun p : Sample n ι => ψ p.1 p.2.1 p.2.2.2) :=
    measurable_from_prod_countable_right fun i => (hψm i).comp (measurable_fst.prodMk measurable_snd.snd)
  have hχ : Measurable (fun p : Sample n ι => detectorBufferedCutoff 2 (ψ p.1 p.2.1) p.2.2.2) :=
    Real.smoothTransition.continuous.measurable.comp ((hψ'.const_mul (4:ℝ)).sub_const 2)
  have hB : MeasurableSet B := (measurableSet_eq_fun hχ measurable_const).compl
  have hc' : Measurable (L.shortLocalField hn g) :=
    L.scaledGradient_measurable.sub
      (L.potentialBivector_measurable hn hgm hg hρ (q := fun t r => r*t) (measurable_snd.mul measurable_fst))
  have hC : MeasurableSet C := measurableSet_lt measurable_const hc'.norm
  have hZero (i : ι) : Measurable (fun t => ∫ y,max (-g i t y) 0 ∂weighted ρ) :=
    ((hgm i).neg.max measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hQ : Measurable (fun p : DetectorSample ι => Q p.1 p.2.1) :=
    measurable_from_prod_countable_right fun i => ((hε i).add (hZero i)).ennreal_ofReal.comp measurable_fst
  let X := fun p => L.detectorObservedEvent 1 B p
  let Y := fun p => L.detectorObservedEvent 1 C p
  have hX : Measurable X := L.detectorObservedEvent_measurable 1 hB
  have hY : Measurable Y := L.detectorObservedEvent_measurable 1 hC
  have hEq : (fun p => ENNReal.ofReal (L.detectorLoss hn g ψ ε c γ p)) =ᵐ[ν]
      fun p => ENNReal.ofReal c*X p+ENNReal.ofReal c*Y p+Q p.1 p.2.1 := by
    filter_upwards [L.detectorObservedEvent_ne_top hn hh (by norm_num : (0:ℝ) < 1) B,
      L.detectorObservedEvent_ne_top hn hh (by norm_num : (0:ℝ) < 1) C] with p hp hq
    let w := (ε p.1 p.2.1).real univ
    let z := ∫ y,max (-g p.1 p.2.1 y) 0 ∂weighted ρ
    have hw : 0 ≤ w := ENNReal.toReal_nonneg
    have hz : 0 ≤ z := integral_nonneg fun _ => le_max_right _ _
    have hPx : 0 ≤ c*(X p).toReal := mul_nonneg hc ENNReal.toReal_nonneg
    have hPy : 0 ≤ c*(Y p).toReal := mul_nonneg hc ENNReal.toReal_nonneg
    have he : L.detectorLoss hn g ψ ε c γ p = c*(X p).toReal+c*(Y p).toReal+w+z := by
      simp only [detectorLoss,X,Y,detectorObservedEvent,Measure.real,one_mul]
      rfl
    rw [he,add_assoc (_+_) w z,ENNReal.ofReal_add (add_nonneg hPx hPy) (add_nonneg hw hz),
      ENNReal.ofReal_add hPx hPy,ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hc,
      ENNReal.ofReal_toReal hp,ENNReal.ofReal_toReal hq]
  rw [lintegral_congr_ae hEq,lintegral_add_left (show Measurable (fun p => ENNReal.ofReal c*X p+ENNReal.ofReal c*Y p)
    from (hX.const_mul _).add (hY.const_mul _)),
    lintegral_add_left (show Measurable (fun p => ENNReal.ofReal c*X p) from hX.const_mul _),
    lintegral_const_mul _ hX,lintegral_const_mul _ hY]
  have heX : (∫⁻ p,X p ∂ν) = L.observationLaw h 1 B := L.detectorObservedEvent_lintegral h 1 hB
  have heY : (∫⁻ p,Y p ∂ν) = L.observationLaw h 1 C := L.detectorObservedEvent_lintegral h 1 hC
  rw [heX,heY]
  congr 1
  change (∫⁻ p,Q p.1 p.2.1 ∂L.detectorLaw h) = _
  rw [L.detectorLaw_lintegral h hQ]
  let _ : IsProbabilityMeasure (recoveryAverageLaw h) := recoveryAverageLaw_probability hh
  unfold recoveryBracket
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  change (∫⁻ _r : ℝ,Q i t ∂recoveryAverageLaw h) = Q i t
  rw [lintegral_const,IsProbabilityMeasure.measure_univ (μ := recoveryAverageLaw h),mul_one]

end RecoveryGradientList

end YauGap.Recovery
