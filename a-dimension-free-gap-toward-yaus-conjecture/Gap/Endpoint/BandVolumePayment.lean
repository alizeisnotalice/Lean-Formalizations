module

public import Gap.Endpoint.CommonBandVolumeTime
public import Gap.Endpoint.CommonScaleMassReduction

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Comparison Heat Transport
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

def CommonPhysicalSources.bandDensityMass (Q : CommonPhysicalSources hn p h s ι)
    (c C t z : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in centralBand c C s Q.scale t, ENNReal.ofReal (Q.density (z*t) x) ∂round n

private def bandDensityOnVolume (Q : CommonPhysicalSources hn p h s ι)
    (c C : ℝ) (r : (ℝ × ℝ) × Amb n) : ℝ≥0∞ :=
  {q : (ℝ × ℝ) × Amb n | q.2 ∈ centralBand c C s Q.scale q.1.1}.indicator
    (fun q => ENNReal.ofReal (Q.density (q.1.2*q.1.1) q.2)) r

set_option maxHeartbeats 1000000 in
private theorem bandDensityOnVolume_measurable (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) (c C : ℝ) :
    Measurable (bandDensityOnVolume Q c C) := by
  let V (r : (ℝ × ℝ) × Amb n) := Q.scale r.1.1 r.2
  let I := {r : (ℝ × ℝ) × Amb n | c*s ≤ V r ∧ V r ≤ C*s}
  let K (r : (ℝ × ℝ) × Amb n) := ENNReal.ofReal (Q.density (r.1.2*r.1.1) r.2)
  have hProj : Measurable (fun r : (ℝ × ℝ) × Amb n => (r.1.1,r.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hProd : Measurable (fun r : (ℝ × ℝ) × Amb n => (r.1.2*r.1.1,r.2)) :=
    (measurable_fst.snd.mul measurable_fst.fst).prodMk measurable_snd
  have hScale : Measurable (Function.uncurry Q.scale) := Q.scale_joint_measurable hs
  have hV : Measurable V := by
    change Measurable ((Function.uncurry Q.scale) ∘
      (fun r : (ℝ × ℝ) × Amb n => (r.1.1,r.2)))
    exact hScale.comp hProj
  have hI : MeasurableSet I := (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hDen : Measurable (Function.uncurry Q.density) := Q.density_joint_measurable hs
  have hK : Measurable K := by
    change Measurable (fun r => ENNReal.ofReal (((Function.uncurry Q.density) ∘
      (fun q : (ℝ × ℝ) × Amb n => (q.1.2*q.1.1,q.2))) r))
    exact (hDen.comp hProd).ennreal_ofReal
  exact hK.indicator hI

private theorem bandDensityMass_eq (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) (c C t z : ℝ) :
    Q.bandDensityMass c C t z = ∫⁻ x, bandDensityOnVolume Q c C ((t,z),x) ∂round n := by
  unfold CommonPhysicalSources.bandDensityMass
  rw [← lintegral_indicator (band_measurable Q hs c C t)]
  rfl

theorem CommonPhysicalSources.bandDensityMass_measurable (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) (c C : ℝ) :
    Measurable (Function.uncurry (Q.bandDensityMass c C)) := by
  have he : Function.uncurry (Q.bandDensityMass c C) =
      fun r => ∫⁻ x, bandDensityOnVolume Q c C (r,x) ∂round n :=
    funext fun r => bandDensityMass_eq Q hs c C r.1 r.2
  rw [he]
  exact (bandDensityOnVolume_measurable Q hs c C).lintegral_prod_right'

private theorem ofReal_integral_le_positive_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : 0 ≤ᵐ[μ] g) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hI : Integrable g μ
  · exact (ofReal_integral_eq_lintegral_ofReal hI hg).le
  · rw [integral_undef hI,ENNReal.ofReal_zero]
    exact zero_le

/-- Lower band membership is paid by the actual heat densities at the
same admissible outer times as the common moving scale. -/
theorem CommonPhysicalSources.band_volume_payment (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {c C T : ℝ} (hc : 0 < c) (hT : 0 < T) (hTU : T ≤ Q.U)
    (hTail : (2/3:ℝ)*(T^96/Q.U^144) ≤ c/2) :
    (∫⁻ t, ENNReal.ofReal (c*s/(2*t))*(round n) (centralBand c C s Q.scale t) ∂logTime T) ≤
      ∫⁻ z in Ioi (1:ℝ), ENNReal.ofReal (96/z^96)*
        (∫⁻ t, Q.bandDensityMass c C t z ∂logTime T) := by
  let B := fun t => centralBand c C s Q.scale t
  let H := bandDensityOnVolume Q c C
  let D := Q.bandDensityMass c C
  let μ := logTime T
  let ν := volume.restrict (Ioi (1:ℝ))
  let a z := ENNReal.ofReal (96/z^96)
  have hH := bandDensityOnVolume_measurable Q hs.le c C
  have ha : Measurable a := (measurable_const.div (measurable_id.pow_const (96:ℕ))).ennreal_ofReal
  have hTime : ∀ᵐ t ∂μ, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hPoint : ∀ᵐ t ∂μ, ENNReal.ofReal (c*s/(2*t))*(round n) (B t) ≤ ∫⁻ z, a z*D t z ∂ν := by
    filter_upwards [hTime] with t ht
    have hBt := band_measurable Q hs.le c C t
    rw [← show (∫⁻ x in B t, ENNReal.ofReal (c*s/(2*t)) ∂round n) =
      ENNReal.ofReal (c*s/(2*t))*(round n) (B t) from by rw [lintegral_const,Measure.restrict_apply_univ]]
    have hHt : Measurable (fun r : Amb n × ℝ => H ((t,r.2),r.1)) :=
      hH.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    have hSwap : (∫⁻ x in B t, ∫⁻ z, a z*H ((t,z),x) ∂ν ∂round n) =
        ∫⁻ z, a z*D t z ∂ν := by
      rw [lintegral_lintegral_swap ((ha.comp measurable_snd).mul hHt).aemeasurable]
      apply lintegral_congr
      intro z
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change a z*(∫⁻ x in B t, H ((t,z),x) ∂round n) = a z*(Q.bandDensityMass c C t z)
      rw [bandDensityMass_eq Q hs.le]
      congr 1
      rw [← lintegral_indicator hBt]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ B t
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        exact (indicator_of_notMem (show ((t,z),x) ∉ {q : (ℝ × ℝ) × Amb n |
          q.2 ∈ centralBand c C s Q.scale q.1.1} from hx) _).symm
    rw [← hSwap]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (round_support n),ae_restrict_mem hBt] with x hx hxB
    have hPt := Q.band_volume_pointwise_reduction hs hc hT hTU hTail ht hx hxB.1
    have hPos : 0 ≤ᵐ[ν] fun z => 96*Q.density (z*t) x/z^96 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with z hz
      have hz₀ := zero_lt_one.trans hz
      have hPos := (Q.density_measurable_bounded hs hx).2.1 (z*t) (mul_pos hz₀ ht.1)
      exact div_nonneg (mul_nonneg (by norm_num) hPos) (pow_nonneg hz₀.le _)
    apply (ENNReal.ofReal_le_ofReal hPt).trans ((ofReal_integral_le_positive_lintegral hPos).trans_eq ?_)
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with z hz
    have hz₀ := zero_lt_one.trans hz
    have hK : H ((t,z),x) = ENNReal.ofReal (Q.density (z*t) x) :=
      indicator_of_mem (show ((t,z),x) ∈ {q : (ℝ × ℝ) × Amb n |
        q.2 ∈ centralBand c C s Q.scale q.1.1} from hxB) _
    rw [hK,show a z = ENNReal.ofReal (96/z^96) from rfl,← ENNReal.ofReal_mul
      (div_nonneg (by norm_num) (pow_nonneg hz₀.le _))]
    congr 1
    ring
  apply (lintegral_mono_ae hPoint).trans_eq
  rw [lintegral_lintegral_swap ((ha.comp measurable_snd).mul (Q.bandDensityMass_measurable hs.le c C)).aemeasurable]
  apply lintegral_congr
  intro z
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end YauGap.Endpoint
