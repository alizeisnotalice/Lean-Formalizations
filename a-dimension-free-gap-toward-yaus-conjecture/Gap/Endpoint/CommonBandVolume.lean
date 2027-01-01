module

public import Gap.Endpoint.BandVolumePayment

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Comparison Heat Transport
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

private theorem band_pareto_power {k : ℕ} (hk : k < 95) :
    (∫⁻ z in Ioi (1:ℝ), ENNReal.ofReal (96/z^96)*ENNReal.ofReal (z^k)) =
      ENNReal.ofReal ((96:ℝ)/(95-(k:ℝ))) := by
  let a : ℝ := (k:ℝ)-96
  have hka : (k:ℝ) < 95 := by exact_mod_cast hk
  have ha : a < -1 := by unfold a; linarith only [hka]
  have hI : IntegrableOn (fun z => 96*z^a) (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul 96
  have hNon : ∀ᵐ z ∂volume.restrict (Ioi (1:ℝ)), 0 ≤ 96*z^a := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with z hz
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg ((zero_lt_one.trans hz).le) _)
  calc
    _ = ∫⁻ z in Ioi (1:ℝ), ENNReal.ofReal (96*z^a) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with z hz
      have hz₀ := zero_lt_one.trans hz
      rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) (pow_nonneg hz₀.le _))]
      congr 1
      dsimp only [a]
      rw [Real.rpow_sub hz₀,Real.rpow_natCast,show (96:ℝ) = (96:ℕ) by norm_num,Real.rpow_natCast]
      ring
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI hNon,integral_const_mul,
        integral_Ioi_rpow_of_lt ha zero_lt_one,Real.one_rpow, ← mul_div_assoc]
      congr 1
      rw [show a+1 = -(95-(k:ℝ)) by unfold a; ring,div_neg]
      ring

set_option maxHeartbeats 4000000 in
/-- The volume line of (M:6), for the actual physical common moving
scale. The only further smallness condition is that its artificial
ceiling contribution is less than half the lower band level. This
condition depends on the upper time and the band, and is independent
of dimension, ellipticity, and the selected scale s. -/
theorem CommonPhysicalSources.band_round_volume_logTime_bound
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ Q.U) (hTail : (2/3:ℝ)*(T^96/Q.U^144) ≤ c/2) :
    let J := 2*Real.exp 2 * (20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)) * 240001 * 15360001^2
    let K := ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
      (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
    (∫⁻ t, ENNReal.ofReal (s/t)*(round n) (centralBand c C s Q.scale t) ∂logTime T) ≤
      ENNReal.ofReal (2/c)*
        ((Q.law univ)*ENNReal.ofReal ((96:ℝ)/92*J)+ENNReal.ofReal ((96:ℝ)/91*(K/4))) := by
  let J := 2*Real.exp 2 * (20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)) * 240001 * 15360001^2
  let K := ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
    (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
  let μ := logTime T
  let ν := volume.restrict (Ioi (1:ℝ))
  let B := fun t => centralBand c C s Q.scale t
  let D := Q.bandDensityMass c C
  let a z := ENNReal.ofReal (96/z^96)
  have ha : Measurable a := (measurable_const.div (measurable_id.pow_const (96:ℕ))).ennreal_ofReal
  have hTime : ∀ᵐ t ∂μ, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have htU' : T ≤ Q.U := by linarith only [hTU,hT]
  have hWhole := Q.band_volume_payment hs (C := C) hc hT htU' hTail
  have hPow : ∀ᵐ z ∂ν, (∫⁻ t, D t z ∂μ) ≤
      (Q.law univ)*ENNReal.ofReal (J*z^3)+ENNReal.ofReal (K*z^4/4) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with z hz
    exact Q.density_round_band_logTime hs hc hcc hT hT₁ hTU hz.le
  have hJ : 0 ≤ J := by
    have := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold J
    positivity
  have hK : 0 ≤ K := Finset.sum_nonneg fun i hi => by
    have := Q.positive i hi
    have := (Q.component i).ε_pos
    change 0 ≤ Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
      (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
    unfold commonAuxiliaryCorrectionCoeff
    positivity
  have hMellin :
      (∫⁻ z, a z*(∫⁻ t, D t z ∂μ) ∂ν) ≤
        (Q.law univ)*ENNReal.ofReal ((96:ℝ)/92*J)+ENNReal.ofReal ((96:ℝ)/91*(K/4)) := by
    have hD : ∀ᵐ z ∂ν, a z*(∫⁻ t, D t z ∂μ) ≤
        a z*((Q.law univ)*ENNReal.ofReal (J*z^3)+ENNReal.ofReal (K*z^4/4)) :=
      hPow.mono fun _ hz => mul_le_mul' le_rfl hz
    apply (lintegral_mono_ae hD).trans
    simp_rw [mul_add]
    have hE : (fun z => a z*(Q.law univ*ENNReal.ofReal (J*z^3))) =
        (fun z => (Q.law univ*ENNReal.ofReal J)*(a z*ENNReal.ofReal (z^3))) := by
      funext z
      rw [ENNReal.ofReal_mul hJ]
      ac_rfl
    have hF : (fun z => a z*ENNReal.ofReal (K*z^4/4)) =
        (fun z => ENNReal.ofReal (K/4)*(a z*ENNReal.ofReal (z^4))) := by
      funext z
      rw [show K*z^4/4 = (K/4)*z^4 by ring,ENNReal.ofReal_mul (div_nonneg hK (by norm_num))]
      ac_rfl
    change (∫⁻ z, ((fun z => a z*(Q.law univ*ENNReal.ofReal (J*z^3)))+
      (fun z => a z*ENNReal.ofReal (K*z^4/4))) z ∂ν) ≤ _
    have hI4 : Measurable (fun z : ℝ => ENNReal.ofReal (K/4)*(a z*ENNReal.ofReal (z^4))) := by
      exact measurable_const.mul (ha.mul (measurable_id.pow_const (4:ℕ)).ennreal_ofReal)
    rw [hE,hF]
    simp only [Pi.add_apply]
    rw [lintegral_add_right _ hI4]
    let _ : IsFiniteMeasure Q.law := law_finite Q hs.le
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change (Q.law univ*ENNReal.ofReal J)*(∫⁻ z in Ioi (1:ℝ), ENNReal.ofReal (96/z^96)*ENNReal.ofReal (z^3))+
      ENNReal.ofReal (K/4)*(∫⁻ z in Ioi (1:ℝ), ENNReal.ofReal (96/z^96)*ENNReal.ofReal (z^4)) ≤ _
    rw [band_pareto_power (k := 3) (by norm_num),band_pareto_power (k := 4) (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    rw [mul_assoc, ← ENNReal.ofReal_mul hJ,← ENNReal.ofReal_mul (div_nonneg hK (by norm_num))]
    apply le_of_eq
    congr 2 <;> ring
  change (∫⁻ t, ENNReal.ofReal (s/t)*(round n) (B t) ∂μ) ≤ _
  have hRescale : (∫⁻ t, ENNReal.ofReal (s/t)*(round n) (B t) ∂μ) =
      ENNReal.ofReal (2/c)*(∫⁻ t, ENNReal.ofReal (c*s/(2*t))*(round n) (B t) ∂μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [hTime] with t ht
    rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg (by norm_num) hc.le)]
    congr 2
    field_simp [hc.ne',ht.1.ne']
  rw [hRescale]
  exact mul_le_mul' le_rfl (hWhole.trans hMellin)

end YauGap.Endpoint
