module

public import Gap.Endpoint.BandHeatPrimitive
public import Gap.Endpoint.PositivePrimitiveAlgebra

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Heat Recovery Transport
open scoped ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The common source bound on the actual moving band retains the
fractional gain when the heat time is shortened. -/
theorem CommonPhysicalSources.fractional_band_volume_primitive (Q : CommonPhysicalSources hn p h s ι)
    {c C T t r M : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    (hr : r ∈ Ioc 0 1) (hM : 0 ≤ M)
    {F : Amb n → ℝ} (hF : Integrable F (round n))
    (hDom : F ≤ᵐ[round n] (M/s) • commonBandVolumeDensity Q (centralBand c C s Q.scale t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    positiveHeatPrimitive n (r*t) F x ≤ ENNReal.ofReal (M*massConstant C*r^Comparison.gainExponent) := by
  let S := centralBand c C s Q.scale t
  have hS : MeasurableSet S := band_measurable Q B.hs.le c C t
  let W := commonBandVolumeDensity Q S
  have hW : Integrable W (round n) := Q.bandVolumeDensity_integrable B.hs.le hS
  have hFac : 0 ≤ M/s := div_nonneg hM B.hs.le
  have hp : positiveHeatPrimitive n (r*t) W x = primitiveMass (Q.law.restrict S) r t x := by
    unfold positiveHeatPrimitive primitiveMass
    rw [restrict_Ioo_eq_restrict_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 (r*t)))] with l hl
    rw [common_measureHeat_eq_bandVolume Q B.hs.le hS hl.1]
  apply (positiveHeatPrimitive_mono_source hn hx hF (hW.const_mul (M/s)) hDom).trans
  change positiveHeatPrimitive n (r*t) ((M/s) • W) x ≤ _
  rw [positiveHeatPrimitive_smul n hFac W,hp]
  apply (mul_le_mul' le_rfl (B.row ht hr hx)).trans_eq
  rw [← ENNReal.ofReal_mul hFac]
  congr 1
  unfold spatialMass
  field_simp [B.hs.ne']

end YauGap.Endpoint
