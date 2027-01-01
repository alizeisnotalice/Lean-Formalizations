module

public import Gap.Core.Components.Trace
public import Gap.Angular.RankThreeBandJet

/-! # The true common trace on lengths of tangential rank-three tests -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1100000 in
theorem common_rank_three_trace (B : Transport.Range S c C T) {t h : ℝ}
    (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1) (hsmall : h*t ≤ 1)
    (F : SmoothRankThreeFields n) (hF : TangentRankThree F.val) :
    (∫ x in centralBand c C s S.scale t, S.weight x*‖F.val x‖^2 ∂weighted ρ) ≤
      Components.traceConstant C*s*h^(49/100 : ℝ)*‖rankThreeSobolevJet n (h*t) F‖^2 := by
  let τ := weighted ρ
  let Bset := centralBand c C s S.scale t
  let μ := S.law.restrict Bset
  let k := Components.traceConstant C*s*h^(49/100 : ℝ)
  let L := h*t
  have hL : 0 < L := mul_pos hh.1 ht.1
  have hk : 0 ≤ k := by
    exact mul_nonneg (mul_nonneg (Components.traceConstant_nonneg (B.hc.trans_le B.hcc).le) B.hs.le)
      (Real.rpow_nonneg hh.1.le _)
  have hB := Transport.band_measurable S B.hs.le c C t
  have hm := (S.weight_bounded B.hs.le).2.1
  let : IsFiniteMeasure S.law := Transport.law_finite S B.hs.le
  have hμ := ae_restrict_of_ae (s := Bset) (Transport.law_support S)
  have hV := smoothRankThree F
  have hE := rankThree_covariant_energy_le_jet hn hL hsmall F hF
  let E x := L⁻¹*‖F.val x‖^2+rankThreeGradientSq F.val x
  have hEi : Integrable E (round n) :=
    round_integrable_of_continuous (((hV.continuous.norm.pow 2).const_mul _).add (rankThreeGradientSq_continuous hV))
  have hBound : (∫ x, ‖F.val x‖^2 ∂μ) ≤ k*‖rankThreeSobolevJet n L F‖^2 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let a := δ/(k*L⁻¹+1)
    have ha : 0 < a := div_pos hδ (by positivity)
    let Y := regularizedLength a F.val
    have hY : ContDiff ℝ ∞ Y := regularizedLength_smooth ha hV
    have he (x : Amb n) : Y x^2 = ‖F.val x‖^2+a := regularizedLength_sq ha.le _ _
    have hLo : (∫ x,‖F.val x‖^2 ∂μ) ≤ ∫ x,Y x^2 ∂μ := by
      apply integral_mono
        ((memLp_roundSupport hμ (hV.continuous.norm.pow 2)).integrable (by norm_num))
        ((memLp_roundSupport hμ (hY.continuous.pow 2)).integrable (by norm_num))
      intro x
      exact (le_add_of_nonneg_right ha.le).trans_eq (he x).symm
    have hUp : scalarFirstEnergy L Y ≤ (∫ x,E x ∂round n)+L⁻¹*a := by
      unfold scalarFirstEnergy
      rw [← show (∫ _ : Amb n,L⁻¹*a ∂round n) = L⁻¹*a by simp,← integral_add hEi (integrable_const _)]
      apply integral_mono_ae
        (round_integrable_of_continuous (((hY.continuous.pow 2).const_mul _).add ((contDiff_gradS hY).continuous.norm.pow 2)))
        (hEi.add (integrable_const _))
      filter_upwards [round_support n] with x hx
      have hgrad := regularized_rankThree_length_gradSq_le hn ha hV hF hx
      change ‖gradS Y x‖^2 ≤ rankThreeGradientSq F.val x at hgrad
      change L⁻¹*Y x^2+‖gradS Y x‖^2 ≤ E x+L⁻¹*a
      rw [he]
      dsimp only [E]
      linarith only [hgrad]
    have hTrace : (∫ x,Y x^2 ∂μ) ≤ k*scalarFirstEnergy L Y := Components.common_trace B ht hh hY
    have hδ' : k*(L⁻¹*a) ≤ δ := by
      unfold a
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < k*L⁻¹+1)]
      nlinarith only [hδ]
    have hR := hLo.trans (hTrace.trans (mul_le_mul_of_nonneg_left hUp hk))
    have hJ := mul_le_mul_of_nonneg_left hE hk
    change k*(∫ x,E x ∂round n) ≤ _ at hJ
    linarith only [hR,hJ,hδ']
  change (∫ x,‖F.val x‖^2 ∂(τ.withDensity fun x => ENNReal.ofReal (S.weight x)).restrict Bset) ≤ _ at hBound
  rw [restrict_withDensity hB,integral_withDensity_eq_integral_toReal_smul₀
    (hm.mono_measure Measure.restrict_le_self).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hBound
  refine (le_of_eq ?_).trans hBound
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change S.weight x*‖F.val x‖^2 = (ENNReal.ofReal (S.weight x)).toReal • ‖F.val x‖^2
    rw [ENNReal.toReal_ofReal ((S.weight_bounded B.hs.le).1 x),smul_eq_mul]

end YauGap.Geometry
