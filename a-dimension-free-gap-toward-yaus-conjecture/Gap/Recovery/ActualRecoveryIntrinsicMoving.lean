module

public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts
public import Gap.Geometry.CommonGradientLawM6

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s T : ℝ} {ι : Type*}

/-- The fifth intrinsic gradient is paid by the actual M6 common law
cost, on precisely the retained cutoff where its density has a positive
lower bound. -/
theorem actual_recovery_intrinsic_moving_cost
    (Q : ℕ→CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    (I : Finset ℕ) (m : ℕ→ℝ≥0∞) (η : ℕ→ℝ→Amb n→ℝ)
    (hηm : ∀ i,Measurable (Function.uncurry (η i))) (hTU : ∀ i∈I,2*T≤(Q i).U)
    {w : ℝ} (hw : 0<w)
    (hSupp : ∀ i∈I,∀ t x,‖x‖=Real.sqrt n → 0<η i t x →
      x∈centralBand (1/8) 16 s (Q i).scale t)
    (hW : ∀ i∈I,∀ t,∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x) :
    recoveryBracket I m T (fun i t => ∫⁻ x in {x | 0<η i t x},
      ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂weighted ρ)≤
      ENNReal.ofReal w⁻¹*(∑ i∈I,m i*∫⁻ t,∫⁻ x in centralBand (1/8) 16 s (Q i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  unfold recoveryBracket
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc,mul_comm (ENNReal.ofReal w⁻¹) (m i),mul_assoc]
  apply mul_le_mul' le_rfl
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hTime : ∀ᵐ t ∂logTime T,t∈Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hTime] with t ht
  let U := {x | 0<η i t x}
  let B := centralBand (1/8) 16 s (Q i).scale t
  let E x := ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x)
  have hU : MeasurableSet U :=
    (measurableSet_lt measurable_const (hηm i)).preimage (measurable_const.prodMk measurable_id)
  have hB : MeasurableSet B := Transport.band_measurable (Q i) hs.le (1/8) 16 t
  have hT : t∈Ioc 0 (Q i).U := ⟨ht.1,by linarith only [ht.1,ht.2,hTU i hi]⟩
  have hg₀ : Measurable (fun x : Amb n=>gradS ((Q i).scale t) x) := by
    have h := (common_scale_gradient_borel (Q i) hs).comp
      (measurable_const.prodMk measurable_id : Measurable (fun x : Amb n=>(t,x)))
    change Measurable (fun x => if t∈Ioc 0 (Q i).U then gradS ((Q i).scale t) x else 0) at h
    simpa only [ite_eq_left hT] using h
  have hg := hg₀.const_smul s⁻¹
  have hA : Continuous (fun q : Amb n×Amb n=>A q.1 q.2) :=
    (pair.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hE : Measurable E := ((hA.measurable.comp (measurable_id.prodMk hg)).inner hg).ennreal_ofReal
  have hWm := ((Q i).weight_bounded hs.le).2.1.aemeasurable.ennreal_ofReal
  change (∫⁻ x in U,E x ∂weighted ρ) ≤
    ENNReal.ofReal w⁻¹*(∫⁻ x in B,E x ∂(weighted ρ).withDensity (fun x=>ENNReal.ofReal ((Q i).weight x)))
  rw [setLIntegral_withDensity_eq_lintegral_mul₀' hWm hE.aemeasurable hB,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator hU,← lintegral_indicator hB]
  apply lintegral_mono_ae
  filter_upwards [pair.2.2.1.2.1,hW i hi t] with x hx hWx
  by_cases hxU : x∈U
  · have hxB : x∈B := hSupp i hi t x hx hxU
    rw [indicator_of_mem hxU,indicator_of_mem hxB]
    have hOne : (1:ℝ≥0∞)≤ENNReal.ofReal w⁻¹*ENNReal.ofReal ((Q i).weight x) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [← div_eq_inv_mul]; exact (one_le_div hw).mpr (hWx hxU))
    exact (one_mul (E x)).symm.le.trans ((mul_le_mul' hOne le_rfl).trans_eq (mul_assoc _ _ _))
  · rw [indicator_of_notMem hxU]
    exact bot_le

end YauGap.Recovery
