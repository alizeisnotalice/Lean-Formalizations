module

public import Gap.Recovery.RecoveryDetectorLoss
public import Gap.Recovery.WeakRecoveryListFields

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakDetectorLossMeasurableSpace : MeasurableSpace (FixedBivectors n) := borel _
local instance weakDetectorLossBorelSpace : BorelSpace (FixedBivectors n) := ⟨rfl⟩
local instance weakDetectorLossWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

namespace RecoveryGradientList

variable {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

def weakDetectorFieldBad (J : L.WeakRecoveryJets hn g) (γ : ℝ) : Set (Sample n ι) :=
  {p | γ < ‖weakShortLocalField J p‖}

def weakDetectorLoss (J : L.WeakRecoveryJets hn g) (ψ : ι → ℝ → Amb n → ℝ)
    (ε : ι → ℝ → Measure (Amb n)) (c γ : ℝ) (p : DetectorSample ι) : ℝ :=
  c*(L.detectorObservedEvent 1 (detectorCutoffBad ψ) p).toReal+
    c*(L.detectorObservedEvent 1 (weakDetectorFieldBad J γ) p).toReal+
    (ε p.1 p.2.1).real univ+∫ y,max (-g p.1 p.2.1 y) 0 ∂weighted L.ρ

theorem detectorCutoffBad_measurable {ψ : ι → ℝ → Amb n → ℝ}
    (hψ : ∀ i,Measurable (Function.uncurry (ψ i))) :
    MeasurableSet (detectorCutoffBad ψ) := by
  have hψ' : Measurable (fun p : Sample n ι => ψ p.1 p.2.1 p.2.2.2) :=
    measurable_from_prod_countable_right fun i => (hψ i).comp (measurable_fst.prodMk measurable_snd.snd)
  have hχ : Measurable (fun p : Sample n ι => detectorBufferedCutoff 2 (ψ p.1 p.2.1) p.2.2.2) :=
    Real.smoothTransition.continuous.measurable.comp ((hψ'.const_mul (4:ℝ)).sub_const 2)
  exact (measurableSet_eq_fun hχ measurable_const).compl

theorem weakDetectorFieldBad_measurable (J : L.WeakRecoveryJets hn g) (γ : ℝ) :
    MeasurableSet (weakDetectorFieldBad J γ) :=
  measurableSet_lt measurable_const (weakShortLocalField_measurable J).norm

theorem weakDetectorLoss_measurable (J : L.WeakRecoveryJets hn g)
    {ψ : ι → ℝ → Amb n → ℝ} {ε : ι → ℝ → Measure (Amb n)}
    (hG : ∀ i,Measurable (Function.uncurry (g i))) (hψ : ∀ i,Measurable (Function.uncurry (ψ i)))
    (hε : ∀ i,Measurable (fun t => (ε i t).real univ)) (c γ : ℝ) :
    Measurable (weakDetectorLoss J ψ ε c γ) := by
  let B := detectorCutoffBad ψ
  let C := weakDetectorFieldBad J γ
  have hB : Measurable (L.detectorObservedEvent 1 B) := L.detectorObservedEvent_measurable 1 (detectorCutoffBad_measurable hψ)
  have hC : Measurable (L.detectorObservedEvent 1 C) := L.detectorObservedEvent_measurable 1 (weakDetectorFieldBad_measurable J γ)
  have he : Measurable (fun p : DetectorSample ι => (ε p.1 p.2.1).real univ) :=
    measurable_from_prod_countable_right fun i => (hε i).comp measurable_fst
  have hg₀ (i : ι) : Measurable (fun t => ∫ y,max (-g i t y) 0 ∂weighted L.ρ) :=
    ((hG i).neg.max measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable (fun p : DetectorSample ι => ∫ y,max (-g p.1 p.2.1 y) 0 ∂weighted L.ρ) :=
    measurable_from_prod_countable_right fun i => (hg₀ i).comp measurable_fst
  exact (((hB.ennreal_toReal.const_mul c).add (hC.ennreal_toReal.const_mul c)).add he).add hg

/-- Integrated loss on the exact physical weak short-time field law. -/
theorem weakDetectorLoss_lintegral (J : L.WeakRecoveryJets hn g)
    {ψ : ι → ℝ → Amb n → ℝ} {ε : ι → ℝ → Measure (Amb n)} {h c : ℝ}
    (γ : ℝ) (hh : 0 < h) (hc : 0 ≤ c)
    (hG : ∀ i,Measurable (Function.uncurry (g i))) (hψ : ∀ i,Measurable (Function.uncurry (ψ i)))
    (hε : ∀ i,Measurable (fun t => (ε i t).real univ)) :
    (∫⁻ p,ENNReal.ofReal (weakDetectorLoss J ψ ε c γ p) ∂L.detectorLaw h) =
      ENNReal.ofReal c*L.observationLaw h 1 (detectorCutoffBad ψ)+
      ENNReal.ofReal c*L.observationLaw h 1 (weakDetectorFieldBad J γ)+
      recoveryBracket L.indices L.weight L.T (fun i t =>
        ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted L.ρ)) := by
  let ν := L.detectorLaw h
  let B := detectorCutoffBad ψ
  let C := weakDetectorFieldBad J γ
  let X := L.detectorObservedEvent 1 B
  let Y := L.detectorObservedEvent 1 C
  let Q := fun i t => ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted L.ρ)
  have hB := detectorCutoffBad_measurable hψ
  have hC := weakDetectorFieldBad_measurable J γ
  have hX : Measurable X := L.detectorObservedEvent_measurable 1 hB
  have hY : Measurable Y := L.detectorObservedEvent_measurable 1 hC
  have hZ (i : ι) : Measurable (fun t => ∫ y,max (-g i t y) 0 ∂weighted L.ρ) :=
    ((hG i).neg.max measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hQ : Measurable (fun p : DetectorSample ι => Q p.1 p.2.1) :=
    measurable_from_prod_countable_right fun i => ((hε i).add (hZ i)).ennreal_ofReal.comp measurable_fst
  have hEq : (fun p => ENNReal.ofReal (weakDetectorLoss J ψ ε c γ p)) =ᵐ[ν]
      fun p => ENNReal.ofReal c*X p+ENNReal.ofReal c*Y p+Q p.1 p.2.1 := by
    filter_upwards [L.detectorObservedEvent_ne_top hn hh (by norm_num : (0:ℝ) < 1) B,
      L.detectorObservedEvent_ne_top hn hh (by norm_num : (0:ℝ) < 1) C] with p hx hy
    let a := c*(X p).toReal
    let b := c*(Y p).toReal
    let w := (ε p.1 p.2.1).real univ
    let z := ∫ y,max (-g p.1 p.2.1 y) 0 ∂weighted L.ρ
    have ha : 0 ≤ a := mul_nonneg hc ENNReal.toReal_nonneg
    have hb : 0 ≤ b := mul_nonneg hc ENNReal.toReal_nonneg
    have hw : 0 ≤ w := ENNReal.toReal_nonneg
    have hz : 0 ≤ z := integral_nonneg fun _ => le_max_right _ _
    change ENNReal.ofReal (a+b+w+z) = ENNReal.ofReal c*X p+ENNReal.ofReal c*Y p+ENNReal.ofReal (w+z)
    rw [add_assoc (_+_) w z,ENNReal.ofReal_add (add_nonneg ha hb) (add_nonneg hw hz),ENNReal.ofReal_add ha hb]
    dsimp only [a,b]
    rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hc,ENNReal.ofReal_toReal hx,ENNReal.ofReal_toReal hy]
  rw [lintegral_congr_ae hEq]
  rw [show (∫⁻ p, ENNReal.ofReal c*X p+ENNReal.ofReal c*Y p+Q p.1 p.2.1 ∂ν) =
      (∫⁻ p,ENNReal.ofReal c*X p ∂ν)+(∫⁻ p,ENNReal.ofReal c*Y p ∂ν)+∫⁻ p,Q p.1 p.2.1 ∂ν by
    simpa only [Pi.add_apply] using (lintegral_add_left
      (μ := ν) ((hX.const_mul (ENNReal.ofReal c)).add (hY.const_mul (ENNReal.ofReal c)))
      (fun p => Q p.1 p.2.1)).trans
        (congrArg (fun z => z+(∫⁻ p,Q p.1 p.2.1 ∂ν))
          (lintegral_add_left (μ := ν) (hX.const_mul (ENNReal.ofReal c)) (fun p => ENNReal.ofReal c*Y p)))]
  rw [lintegral_const_mul _ hX,lintegral_const_mul _ hY]
  change ENNReal.ofReal c*(∫⁻ p,L.detectorObservedEvent 1 B p ∂L.detectorLaw h)+
    ENNReal.ofReal c*(∫⁻ p,L.detectorObservedEvent 1 C p ∂L.detectorLaw h)+(∫⁻ p,Q p.1 p.2.1 ∂L.detectorLaw h) = _
  rw [L.detectorObservedEvent_lintegral h 1 hB,L.detectorObservedEvent_lintegral h 1 hC]
  congr 1
  change (∫⁻ p,Q p.1 p.2.1 ∂L.detectorLaw h) = _
  rw [L.detectorLaw_lintegral h hQ]
  let : IsProbabilityMeasure (recoveryAverageLaw h) := recoveryAverageLaw_probability hh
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
