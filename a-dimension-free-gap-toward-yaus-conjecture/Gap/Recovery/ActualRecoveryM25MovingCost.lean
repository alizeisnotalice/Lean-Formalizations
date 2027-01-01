module

public import Gap.Recovery.ActualRecoveryM25StationaryCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- True moving fifth-coordinate gradient cost, with untruncated
actual log-time integral. Only positive current times are used. -/
theorem actual_recovery_M25_moving_cost
    (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (hs : 0<s) (hT : 0<T) (hT₁ : T≤1) (I : Finset ℕ)
    (m : ℕ → ℝ≥0∞) (η : ℕ → ℝ → Amb n → ℝ)
    (hηm : ∀ i, Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈I, 2*T≤(Q i).U)
    (hTail : ∀ i∈I,(2/3:ℝ)*(T^96/(Q i).U^144)≤(1/8)/2)
    (hSupp : ∀ i∈I, ∀ t x, ‖x‖ = Real.sqrt n → 0 < η i t x →
      x ∈ centralBand (1/8) 16 s (Q i).scale t) :
    recoveryBracket I m T (fun i t => ∫⁻ x in {x | 0 < η i t x},
      ENNReal.ofReal (s*‖s⁻¹ • gradS ((Q i).scale t) x‖^2) ∂round n) ≤
      ENNReal.ofReal (4608*16^2:ℝ) *
        (∑ i∈I,m i*ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget)) := by
  let C := ENNReal.ofReal (4608*16^2:ℝ)
  let G i t := ENNReal.ofReal (s/t)*(round n) {x | 0<η i t x}
  have hG (i : ℕ) (_hi : i∈I) : Measurable (G i) := by
    let U := {z : ℝ×Amb n | 0<η i z.1 z.2}
    have hU : MeasurableSet U := measurableSet_lt measurable_const (hηm i)
    have hF : Measurable (Function.uncurry (fun (t : ℝ) (x : Amb n) =>
      U.indicator (fun _ => (1:ℝ≥0∞)) (t,x))) := measurable_const.indicator hU
    have h := hF.lintegral_prod_right' (ν := round n)
    have he (t : ℝ) : (∫⁻ x,U.indicator (fun _ => (1:ℝ≥0∞)) (t,x) ∂round n) =
        (round n) {x | 0<η i t x} := by
      have hs : MeasurableSet {x | 0<η i t x} := hU.preimage (measurable_const.prodMk measurable_id)
      change (∫⁻ x,{x | 0<η i t x}.indicator (fun _ => (1:ℝ≥0∞)) x ∂round n) = _
      rw [lintegral_indicator_const hs,one_mul]
    change Measurable (fun t => ∫⁻ x,U.indicator (fun _ => (1:ℝ≥0∞)) (t,x) ∂round n) at h
    simp_rw [he] at h
    exact ((measurable_const.div measurable_id).ennreal_ofReal).mul h
  have hA := actual_recovery_area_budget Q hs hT hT₁ I m η hηm hTU hTail hSupp
  change _ ≤ C*_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hA bot_le)
  rw [← recoveryBracket_const_mul I m T hG C]
  apply recoveryBracket_mono_ae
  intro i hi
  have hTime : ∀ᵐ t ∂logTime T, t∈Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hTime] with t ht
  have htU : t≤(Q i).U := by linarith only [ht.1,ht.2,hTU i hi]
  have hm : MeasurableSet {x | 0<η i t x} :=
    (measurableSet_lt measurable_const (hηm i)).preimage (measurable_const.prodMk measurable_id)
  change _ ≤ C*(ENNReal.ofReal (s/t)*(round n) {x | 0<η i t x})
  rw [← mul_assoc,← Measure.restrict_apply_univ,← lintegral_const
    (μ := (round n).restrict {x | 0<η i t x}) (c := C*ENNReal.ofReal (s/t))]
  apply lintegral_mono_ae
  have hhs := (Measure.restrict_le_self : (round n).restrict {x | 0<η i t x} ≤ round n).absolutelyContinuous.ae_le (round_support n)
  filter_upwards [hhs,ae_restrict_mem hm] with x hx hη
  unfold C
  rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤4608*16^2)]
  exact ENNReal.ofReal_le_ofReal (actual_recovery_moving_gradient_point (Q i) hs ht.1 htU hx
    (hSupp i hi t x hx hη))

end YauGap.Recovery
