module

public import Gap.Angular.RankThreeLength
public import Gap.Moving.ActualMovingTrace
public import Gap.Geometry.RankThreeTimeDual

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The true dyadic trace (W10) on lengths of physical rank-three smooth
tensor fields, with the intrinsic covariant squared Hilbert norm. -/
theorem actual_dyadic_rankThree_trace (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (htSmall : (2^53 : ℝ)*Real.exp 1920000*t^24 ≤ 1)
    {j : ℤ} (hj : (2 : ℝ)^j ≤ (t^24)⁻¹)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRankThree V) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
    let C := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
    (∫ x in dyadicBand s v j t, ‖V x‖^2 ∂σ) ≤
      C*(2:ℝ)^j*s*(∫ x,t⁻¹*‖V x‖^2+rankThreeGradientSq V x ∂round n) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let μ := σ.restrict (dyadicBand s v j t)
  let C := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
  let D := C*(2:ℝ)^j*s
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hμ := ae_restrict_of_ae (s := dyadicBand s v j t) (obstacleMeasure_support p h u b)
  have hbound := obstacleMeasure_bound hn p h hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hbound
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ Measure.restrict_le_self
  let E x := t⁻¹*‖V x‖^2+rankThreeGradientSq V x
  have hE : Integrable E (round n) :=
    round_integrable_of_continuous (((hV.continuous.norm.pow 2).const_mul _).add (rankThreeGradientSq_continuous hV))
  apply le_of_forall_pos_le_add
  intro δ hδ
  let a := δ/(D*t⁻¹+1)
  have ha : 0 < a := div_pos hδ (by positivity)
  let V' := regularizedLength a V
  have hV' : ContDiff ℝ ∞ V' := regularizedLength_smooth ha hV
  have hLo : (∫ x,‖V x‖^2 ∂μ) ≤ ∫ x,(V' x)^2 ∂μ := by
    apply integral_mono
      ((memLp_roundSupport hμ (hV.continuous.norm.pow 2)).integrable (by norm_num))
      ((memLp_roundSupport hμ (hV'.continuous.pow 2)).integrable (by norm_num))
    intro x
    change ‖V x‖^2 ≤ (V' x)^2
    rw [show (V' x)^2 = ‖V x‖^2+a from regularizedLength_sq ha.le V x]
    exact le_add_of_nonneg_right ha.le
  have hUp : (∫ x,t⁻¹*(V' x)^2+‖gradS V' x‖^2 ∂round n) ≤ (∫ x,E x ∂round n)+t⁻¹*a := by
    rw [← show (∫ _ : Amb n, t⁻¹*a ∂round n) = t⁻¹*a by simp,← integral_add hE (integrable_const _)]
    apply integral_mono_ae
      (round_integrable_of_continuous (((hV'.continuous.pow 2).const_mul _).add ((contDiff_gradS hV').continuous.norm.pow 2)))
      (hE.add (integrable_const _))
    filter_upwards [round_support n] with x hx
    have hlocal := regularized_rankThree_length_gradSq_le hn ha hV hTan hx
    change t⁻¹*(V' x)^2+‖gradS V' x‖^2 ≤ E x+t⁻¹*a
    rw [show (V' x)^2 = ‖V x‖^2+a from regularizedLength_sq ha.le V x]
    exact (add_le_add_right hlocal _).trans_eq (by unfold E; ring)
  have hTrace := actual_dyadic_band_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU htSmall hj hV'
  have hA : D*(t⁻¹*a) ≤ δ := by
    unfold a
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (show 0 < D*t⁻¹+1 by positivity)]
    nlinarith only [hδ]
  have h := hLo.trans (hTrace.trans (mul_le_mul_of_nonneg_left hUp hD))
  change (∫ x, ‖V x‖^2 ∂μ) ≤ D*((∫ x,E x ∂round n)+t⁻¹*a) at h
  change (∫ x, ‖V x‖^2 ∂μ) ≤ D*(∫ x,E x ∂round n)+δ
  linarith only [h,hA]

end YauGap.Geometry
