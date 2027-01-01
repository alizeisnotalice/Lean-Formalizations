module
public import Gap.Angular.CommonOmittedShortBand
public import Gap.Moving.ActualBandHeatMoments

public import Gap.Recovery.Section10.ActualM13LogSquare

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison
open scoped ENNReal NNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Integrate the actual high-charge primitive square on the same band,
using exact dt/t rather than a uniform-in-time bound on a divergent measure. -/
theorem actual_m13_omitted_time (Q : CommonPhysicalSources hn p pair s ι)
    {c C T η : ℝ} (B : Transport.Range Q c C T) (hT₁ : T ≤ 1)
    (hη : η ∈ Ioc 0 1) (hCut : ∀t ∈ Ioc 0 T,4*cutoffTime t≤Q.U)
    (hSmall : ∀t ∈ Ioc 0 T,C*(2^52:ℝ)*t^48≤1 ∧ C*(2^196:ℝ)*t^36≤1 ∧
      C*Real.exp 1920000*(2^52:ℝ)*t^48≤1)
    (hLog : ∀t ∈ Ioc 0 T,(4*10^9:ℝ)≤ -Real.log t ∧ Real.log C ≤ 3*(-Real.log t))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let C' := 192*C*Real.exp 1935000+bandHeatConstant C
    let P := 68*(D:ℝ)/Real.log 2
    let K₀ := ∫ x,Q.weight x ∂τ
    let K₁ := ∫ x,commonFisherBase Q x ∂τ
    (∫⁻t,∫⁻x,ENNReal.ofReal
      (‖stressHeatPrimitiveGradient τ (commonOmittedWeight Q t) t (η*t) x‖^2)
      ∂(Q.law.restrict (centralBand c C s Q.scale t)) ∂logTime T) ≤
    ENNReal.ofReal ((16*C*C')*s^2*(2*K₁+(1+2*P^2)*K₀)*(T^2/2)) := by
  intro τ C' P K₀ K₁
  let H := (16*C*C')*s^2*(2*K₁+(1+2*P^2)*K₀)
  have hK₀ : 0 ≤ K₀ := integral_nonneg (Q.weight_bounded B.hs.le).1
  have hK₁ : 0 ≤ K₁ := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    exact add_nonneg ((Q.weight_bounded B.hs.le).1 x)
      (div_nonneg (hx.2.2.1 _) ((Q.weight_bounded B.hs.le).1 x))
  have hC' : 0 ≤ C' := by unfold C' bandHeatConstant; positivity [B.hc.trans_le B.hcc]
  have hH : 0 ≤ H := by unfold H; positivity [B.hc.trans_le B.hcc]
  refine le_trans (b:=∫⁻t,ENNReal.ofReal H*ENNReal.ofReal (t^2) ∂logTime T) (lintegral_mono_ae ?_) ?_
  · filter_upwards [Comparison.ae_time T] with t ht
    have h := common_omitted_short_primitive_band_bound Q B.hs ht.1 (ht.2.trans hT₁)
      B.hc B.hcc (B.time ht).1 (hCut t ht) (hSmall t ht).1 (hSmall t ht).2.1
      (hSmall t ht).2.2 (hLog t ht).1 (hLog t ht).2 hD
      (mul_pos hη.1 ht.1)
      ((mul_le_of_le_one_left ht.1.le hη.2).trans (cutoffTime_ge ht.1 (ht.2.trans hT₁)))
    exact h.trans_eq (show _ = ENNReal.ofReal H*ENNReal.ofReal (t^2) by
      rw [←ENNReal.ofReal_mul hH]; congr 1; unfold H; ring)
  · have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t^2)) := (measurable_id.pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul _ hm,
      logTime_square_integral B.hT,←ENNReal.ofReal_mul hH]

end YauGap.Recovery
