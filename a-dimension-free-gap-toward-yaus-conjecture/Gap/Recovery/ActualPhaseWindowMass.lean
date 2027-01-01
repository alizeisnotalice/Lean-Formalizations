module
public import Gap.Recovery.ActualPhaseWindowSupport

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}

theorem phase_bounded_weight_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω→ℝ) (hf : Measurable f) (hB : ∀ x,f x≤1) :
    (∫⁻ x,ENNReal.ofReal (f x) ∂μ)≤μ {x|0<f x} := by
  have hU : MeasurableSet {x|0<f x} := measurableSet_lt measurable_const hf
  calc
    _ ≤ ∫⁻ x,{x|0<f x}.indicator (fun _=>(1:ℝ≥0∞)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hp : x∈{x|0<f x}
      · rw [indicator_of_mem hp]
        exact ENNReal.ofReal_le_one.mpr (hB x)
      · rw [indicator_of_notMem hp]
        change ENNReal.ofReal (f x)≤0
        exact (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp)).le
    _ = _ := by rw [lintegral_indicator_const hU,one_mul]

set_option maxHeartbeats 5000000 in
theorem actual_phase_window_mass_bound
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (w : RecoveryWindow) (hw : w.PhaseBounds) (hj : j∈Finset.Icc 2 J)
    (hTU : ∀ i∈P.indices,2*T≤(P.Q i).U) :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal (w.value (P.ctx i t x)) ∂weighted (I k).ρ)≤
      5*ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)*ENNReal.ofReal 16 := by
  let τ := weighted (I k).ρ
  let a := r.a k
  let η i t x := w.value (P.ctx i t x)
  have hηm (i : ℕ) : Measurable (Function.uncurry (η i)) :=
    w.value_smooth.continuous.measurable.comp (P.ctx_measurable i)
  have hSupp := P.phase_window_support w hw hj
  have hMass := actual_recovery_M26_support P.list rfl rfl P.Q a (r.smooth k).2.1
    (fun _=>rfl) η hηm hTU (fun i hi t x _ hx=>hSupp.1 i hi t x hx)
  have hMass₁ : (∫⁻ x,ENNReal.ofReal (16*a x^2) ∂τ)=ENNReal.ofReal 16 := by
    let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
    have hi : Integrable (fun x=>16*a x^2) τ :=
      ((I k).pair.2.2.1.integrable ((r.smooth k).2.1.continuous.pow 2)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>by positivity),integral_const_mul]
    change ENNReal.ofReal (16*massSq τ a)=_
    rw [r.unit_mass k,mul_one]
  have hMassMono (i : ℕ) (t : ℝ) :
      (∫⁻ x,ENNReal.ofReal (η i t x) ∂τ)≤τ {x|0<η i t x} := by
    have hctx : Measurable (P.ctx i t) := Measurable.of_uncurry_left (P.ctx_measurable i)
    have hm : Measurable (η i t) := w.value_smooth.continuous.measurable.comp hctx
    exact phase_bounded_weight_mass τ (η i t) hm (fun x=>(w.value_between (P.ctx i t x)).2)
  change recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻ x,ENNReal.ofReal (η i t x) ∂τ)≤_
  refine (recoveryBracket_mono_ae P.indices P.list.weight T
    (F:=fun i t=>∫⁻ x,ENNReal.ofReal (η i t x) ∂τ) (G:=fun i t=>τ {x|0<η i t x}) ?_).trans (hMass.trans_eq ?_)
  · intro i hi
    exact Eventually.of_forall (hMassMono i)
  · change 5*ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)*
      (∫⁻ x,ENNReal.ofReal (16*a x^2) ∂τ)=_
    rw [hMass₁]

end YauGap.Recovery
