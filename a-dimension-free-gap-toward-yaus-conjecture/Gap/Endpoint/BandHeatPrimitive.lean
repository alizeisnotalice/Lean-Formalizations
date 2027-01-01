module

public import Gap.Endpoint.WeakCutoffHeatAbsorption
public import Gap.Core.Transport.Residence
public import Gap.Core.Transport.Local

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Heat Recovery Transport
open scoped ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The actual density of the restricted stationary source with respect
to round volume, including the Borel band indicator. -/
def commonBandVolumeDensity (Q : CommonPhysicalSources hn p h s ι)
    (B : Set (Amb n)) : Amb n → ℝ :=
  B.indicator (fun x => ρ x*Q.weight x)

theorem CommonPhysicalSources.bandVolumeDensity_integrable (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) {B : Set (Amb n)} (hB : MeasurableSet B) :
    Integrable (commonBandVolumeDensity Q B) (round n) := by
  obtain ⟨M,hM⟩ := norm_ae_bounded_round (round_support n) h.1.continuous.continuousOn
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hw := Q.weight_bounded hs
  have hi : Integrable Q.weight (round n) := by
    have hwB : ∀ᵐ y ∂round n, Q.weight y ≤ ∑ i ∈ Q.indices, Q.c i * (Q.component i).M ^ 4 :=
      hAC.ae_le hw.2.2
    apply Integrable.of_bound (hw.2.1.mono_ac hAC) _
    exact hwB.mono fun y hy => by rw [Real.norm_of_nonneg (hw.1 y)]; exact hy
  exact (hi.bdd_mul h.1.continuous.aestronglyMeasurable hM).indicator hB

theorem common_measureHeat_eq_bandVolume (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) {B : Set (Amb n)} (hB : MeasurableSet B) {l : ℝ} (hl : 0 < l) (x : Amb n) :
    measureHeat (Q.law.restrict B) l x =
      heatApply (Heat.kernel n) l (commonBandVolumeDensity Q B) x := by
  have hw := Q.weight_bounded hs
  unfold measureHeat CommonPhysicalSources.law
  rw [restrict_withDensity hB,← withDensity_indicator hB,integral_withDensity_eq_integral_toReal_smul₀
    (hw.2.1.aemeasurable.ennreal_ofReal.indicator hB)
    (Eventually.of_forall fun y => by
      by_cases hy : y ∈ B <;> simp [hy,ENNReal.ofReal_lt_top]),
    weighted_integral_eq_mul h,heatApply,ite_eq_right hl.ne']
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change ρ y * (B.indicator (fun z => ENNReal.ofReal (Q.weight z)) y).toReal • Heat.kernel n l x y =
      Heat.kernel n l x y * commonBandVolumeDensity Q B y
    by_cases hy : y ∈ B
    · rw [commonBandVolumeDensity,indicator_of_mem hy,indicator_of_mem hy,ENNReal.toReal_ofReal (hw.1 y)]
      simp only [smul_eq_mul]
      ring
    · rw [commonBandVolumeDensity,indicator_of_notMem hy,indicator_of_notMem hy,ENNReal.toReal_zero,
        zero_smul,mul_zero,mul_zero]

/-- The fixed-time row of (M:9) bounds the genuine volume heat primitive
of any nonnegative source dominated by the common band density on the
scale s. -/
theorem CommonPhysicalSources.band_volume_primitive_bound (Q : CommonPhysicalSources hn p h s ι)
    {c C T t M : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    (hM : 0 ≤ M) {F : Amb n → ℝ} (hF : Integrable F (round n))
    (hDom : F ≤ᵐ[round n] (M/s) • commonBandVolumeDensity Q (centralBand c C s Q.scale t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    positiveHeatPrimitive n t F x ≤ ENNReal.ofReal (M*massConstant C) := by
  let S := centralBand c C s Q.scale t
  have hS : MeasurableSet S := band_measurable Q B.hs.le c C t
  let W := commonBandVolumeDensity Q S
  have hW : Integrable W (round n) := Q.bandVolumeDensity_integrable B.hs.le hS
  have hFac : 0 ≤ M/s := div_nonneg hM B.hs.le
  have hp : positiveHeatPrimitive n t ((M/s) • W) x =
      ENNReal.ofReal (M/s)*primitiveMass (Q.law.restrict S) 1 t x := by
    unfold positiveHeatPrimitive primitiveMass
    rw [one_mul,restrict_Ioo_eq_restrict_Ioc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with y hy
    rw [common_measureHeat_eq_bandVolume Q B.hs.le hS hy.1,← ENNReal.ofReal_mul hFac]
    congr 1
    simp only [heatApply,ite_eq_right hy.1.ne',Pi.smul_apply,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  apply (positiveHeatPrimitive_mono_source hn hx hF (hW.const_mul (M/s)) hDom).trans
  change positiveHeatPrimitive n t ((M/s) • W) x ≤ _
  rw [hp]
  apply (mul_le_mul' le_rfl (B.row ht (by exact ⟨zero_lt_one,le_rfl⟩) hx)).trans_eq
  rw [← ENNReal.ofReal_mul hFac]
  congr 1
  unfold spatialMass
  rw [Real.one_rpow,mul_one]
  field_simp [B.hs.ne']

end YauGap.Endpoint
