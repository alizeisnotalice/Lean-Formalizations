module

public import Gap.Moving.Scale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Moving

open MeasureTheory Set Filter
open scoped Topology

/-- Passing from the time multiplier in the average to the actual heat time
preserves the original normalized average. -/
theorem scaleAverage_changeVariables (m : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    scaleAverage m t = ∫ z in Ioi (1 : ℝ), 96 * m (z * t) / z^97 := by
  let f (l : ℝ) := m l / l^97
  have hchange : (∫ z in Ioi (1 : ℝ), f (z * t)) = t⁻¹ * ∫ l in Ioi t, f l := by
    simpa only [one_mul, smul_eq_mul] using integral_comp_mul_right_Ioi f 1 ht
  have hmul :
      (∫ z in Ioi (1 : ℝ), 96 * m (z * t) / z^97) =
        ∫ z in Ioi (1 : ℝ), (96 * t^97) * f (z * t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hz₀ : z ≠ 0 := ne_of_gt (lt_trans zero_lt_one (mem_Ioi.mp hz))
    simp only [f, mul_pow]
    field_simp
  rw [hmul, integral_const_mul, hchange, scaleAverage, show f = _ by rfl]
  field_simp
  <;> ring

/-- The derivative of the real heat-time tail at a continuity point. -/
theorem hasDerivAt_integral_tail {f : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hf : IntegrableOn f (Ioi a)) (hfc : ContinuousAt f t) :
    HasDerivAt (fun x => ∫ l in Ioi x, f l) (-f t) t := by
  have hfi : IntervalIntegrable f volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mpr
      (hf.mono_set Ioc_subset_Ioi_self)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    ⟨Ioi a, Ioi_mem_nhds hat, hf.aestronglyMeasurable⟩
  have hprimitive := intervalIntegral.integral_hasDerivAt_right hfi hmeas hfc
  have hderiv := hprimitive.const_sub (∫ l in Ioi a, f l)
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hat] with x hx
  have heq := intervalIntegral.integral_Ioi_sub_Ioi hf (mem_Ioi.mp hx).le
  linarith only [heq]

/-- The exact log-time derivative law for the averaged scale in (7.2).
Local continuity is needed only at the lower heat-time endpoint. -/
theorem hasDerivAt_scaleAverage {m : ℝ → ℝ} {a t : ℝ} (ht : 0 < t) (hat : a < t)
    (hm : IntegrableOn (fun l => m l / l^97) (Ioi a)) (hmc : ContinuousAt m t) :
    HasDerivAt (scaleAverage m) (96 * (scaleAverage m t - m t) / t) t := by
  have hc : ContinuousAt (fun l => m l / l^97) t :=
    hmc.div (continuousAt_id.pow 97) (pow_ne_zero _ ht.ne')
  have ht' := hasDerivAt_integral_tail hat hm hc
  have hpoly : HasDerivAt (fun l : ℝ => 96 * l^96) (96 * (96 * t^95)) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSubDiff] using (hasDerivAt_pow 96 t).const_mul 96
  have hprod : HasDerivAt (scaleAverage m)
      (96 * (96 * t^95) * (∫ l in Ioi t, m l / l^97) + 96 * t^96 * -(m t / t^97)) t :=
    hpoly.mul ht'
  convert hprod using 1
  rw [scaleAverage]
  have ht97 : t^97 = t^95 * t^2 := by ring
  have ht96 : t^96 = t^95 * t := by ring
  rw [ht97, ht96]
  field_simp
  <;> ring

end YauGap.Moving
