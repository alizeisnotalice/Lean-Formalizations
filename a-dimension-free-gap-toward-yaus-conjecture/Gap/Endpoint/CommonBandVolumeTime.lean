module

public import Gap.Endpoint.CommonScaleVolumeDensity
public import Gap.Endpoint.DisplacedBandOccupation
public import Gap.Core.Transport.Power
public import Gap.Moving.CompactHeatMoment

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Comparison Heat Transport Transfer
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem CommonPhysicalSources.displaced_band_joint_measurable
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) (c C z : ℝ) :
    Measurable (fun j : ℝ × Amb n => (roundTransition n (z*j.1) j.2) (centralBand c C s Q.scale j.1)) := by
  let V (r : (ℝ × Amb n) × Amb n) := Q.scale r.1.1 r.2
  let I := {r : (ℝ × Amb n) × Amb n | c*s ≤ V r ∧ V r ≤ C*s}
  let K (r : (ℝ × Amb n) × Amb n) := ENNReal.ofReal (kernel n (z*r.1.1) r.1.2 r.2)
  have hV : Measurable V := (Q.scale_joint_measurable hs).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hI : MeasurableSet I := (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hK : Measurable K := (kernel_measurable (measurable_const.mul measurable_fst.fst)
    (measurable_snd.comp measurable_fst) measurable_snd).ennreal_ofReal
  have hF : Measurable (fun j : ℝ × Amb n => ∫⁻ y, I.indicator K (j,y) ∂round n) :=
    (hK.indicator hI).lintegral_prod_right'
  have he : (fun j : ℝ × Amb n => (roundTransition n (z*j.1) j.2) (centralBand c C s Q.scale j.1)) =
      fun j => ∫⁻ y, I.indicator K (j,y) ∂round n := by
    funext j
    have hS := band_measurable Q hs c C j.1
    rw [roundTransition,withDensity_apply _ hS,← lintegral_indicator hS]
    rfl
  rw [he]
  exact hF

theorem CommonPhysicalSources.density_round_band_integrable (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) {l : ℝ} (hl : 0 < l) (S : Set (Amb n)) :
    Integrable (Q.density l) ((round n).restrict S) := by
  by_cases hU : l ≤ Q.U
  · have h := (Q.spatial_jets hs hl).1 l ⟨le_rfl,hU⟩
    exact ((memLp_roundSupport (round_support n) h.continuous).integrable
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).integrableOn
  · have hZ : Q.density l = 0 := by funext y; simp [CommonPhysicalSources.density,hU]
    rw [hZ]
    exact integrable_zero _ _ _

/-- Cost of the actual moving density on the round band, integrated
in logarithmic time at a fixed positive heat-time multiplier. -/
theorem CommonPhysicalSources.density_round_band_logTime
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c C T z : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ Q.U) (hz : 1 ≤ z) :
    let J := 2*Real.exp 2 * (20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)) * 240001 * 15360001^2
    let K := ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
      (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
    (∫⁻ t, ∫⁻ x in centralBand c C s Q.scale t, ENNReal.ofReal (Q.density (z*t) x) ∂round n ∂logTime T) ≤
      (Q.law univ)*ENNReal.ofReal (J*z^3)+ENNReal.ofReal (K*z^4/4) := by
  let J := 2*Real.exp 2 * (20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)) * 240001 * 15360001^2
  let K := ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
    (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
  let L t := ∫⁻ x in centralBand c C s Q.scale t, ENNReal.ofReal (Q.density (z*t) x) ∂round n
  let V t y := (roundTransition n (z*t) y) (centralBand c C s Q.scale t)
  let R t := ∫⁻ y, V t y ∂Q.law
  let W t := ENNReal.ofReal (K*z^4*t^4)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i hi => by
    have hCi := Q.positive i hi
    have hε := (Q.component i).ε_pos
    change 0 ≤ Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
      (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
    unfold commonAuxiliaryCorrectionCoeff
    positivity
  have hR : Measurable (Function.uncurry V) := Q.displaced_band_joint_measurable hs.le c C z
  have hW : Measurable W := (measurable_const.mul (measurable_id.pow_const (4:ℕ))).ennreal_ofReal
  let _ : IsFiniteMeasure Q.law := law_finite Q hs.le
  have hLaw : ∀ᵐ y ∂Q.law, ‖y‖ = Real.sqrt n := law_support Q
  have hTime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hPoint : L ≤ᵐ[logTime T] R+W := by
    filter_upwards [hTime] with t ht
    let B := centralBand c C s Q.scale t
    let l := z*t
    have hl : 0 < l := mul_pos hz₀ ht.1
    by_cases htU : l ≤ Q.U
    · have htL : l ∈ Ioc 0 Q.U := ⟨hl,htU⟩
      have hP := Q.density_round_band_integral hs htL (band_measurable Q hs.le c C t)
      have hPos : ∀ᵐ x ∂(round n).restrict B, 0 ≤ Q.density l x :=
        (ae_restrict_of_ae (round_support n)).mono fun x hx => (Q.density_measurable_bounded hs hx).2.1 l hl
      have hL' : L t = ENNReal.ofReal (∫ x in B, Q.density l x ∂round n) :=
        (ofReal_integral_eq_lintegral_ofReal (Q.density_round_band_integrable hs.le hl B) hPos).symm
      have hVB : ∀ᵐ y ∂Q.law, V t y ≤ 1 := hLaw.mono fun y hy => by
        let _ : IsProbabilityMeasure (roundTransition n l y) := roundTransition_probability hn hl hy
        exact prob_le_one
      have hVR : Integrable (fun y => (V t y).toReal) Q.law := Integrable.of_bound
        ((hR.comp (measurable_const.prodMk measurable_id)).ennreal_toReal.aestronglyMeasurable) 1
        (hVB.mono fun y hy => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top hy)
      have hR' : R t = ENNReal.ofReal (∫ y, (V t y).toReal ∂Q.law) := by
        rw [ofReal_integral_eq_lintegral_ofReal hVR (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
        apply lintegral_congr_ae
        exact hVB.mono fun y hy => (ENNReal.ofReal_toReal (hy.trans_lt ENNReal.one_lt_top).ne).symm
      rw [hL']
      change _ ≤ R t+W t
      rw [hR',show W t = ENNReal.ofReal (K*l^4) by unfold W l; rw [mul_pow,mul_assoc],
        ← ENNReal.ofReal_add (integral_nonneg fun _ => ENNReal.toReal_nonneg) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hP
    · have he : L t = 0 := by
        apply Eq.trans (lintegral_congr fun x => ?_) lintegral_zero
        change ENNReal.ofReal (Q.density l x) = 0
        rw [CommonPhysicalSources.density,ite_eq_right (fun hL => htU hL.2),ENNReal.ofReal_zero]
      rw [he]
      exact zero_le
  apply (lintegral_mono_ae hPoint).trans
  change (∫⁻ t, R t+W t ∂logTime T) ≤ _
  rw [lintegral_add_right R hW]
  have hRupper : ∫⁻ t, R t ∂logTime T ≤ Q.law univ*ENNReal.ofReal (J*z^3) := by
    unfold R
    rw [lintegral_lintegral_swap hR.aemeasurable]
    refine (lintegral_mono_ae (hLaw.mono fun y hy => Q.displaced_band_occupation hs hc hcc hT hTU hz hy)).trans_eq ?_
    rw [lintegral_const,mul_comm]
  have hPow : (∫⁻ t, ENNReal.ofReal (t^4) ∂logTime T) ≤ ENNReal.ofReal (1/4:ℝ) := by
    rw [logTime_formula hT]
    have hInt := log_time_power_lintegral (a := 4) (by norm_num) hT
    rw [show (4:ℝ) = (4:ℕ) by norm_num] at hInt
    simp_rw [Real.rpow_natCast] at hInt
    rw [hInt]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by norm_num))
  have hWupper : ∫⁻ t, W t ∂logTime T ≤ ENNReal.ofReal (K*z^4/4) := by
    unfold W
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ K*z^4 by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul' le_rfl hPow).trans_eq (by
      rw [← ENNReal.ofReal_mul (show 0 ≤ K*z^4 by positivity)]
      congr 1
      ring)
  exact add_le_add hRupper hWupper

end YauGap.Endpoint
