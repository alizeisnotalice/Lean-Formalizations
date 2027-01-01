module
public import Gap.Recovery.ActualPhaseP31BeforeTransport
public import Gap.Recovery.ActualPhaseP31CommonCostReadout

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport TensorProduct
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def actualP31CommonDerivative {B : Transport.Range S c C T} {f : ℝ→ℝ}
    (W : ActualP31CommonJet B f) (t : ℝ) (x : Amb n) : Amb n ⊗[ℝ] Amb n :=
  sphereBivectorCLM n x (A x (W.grad t x))

theorem actual_common_P31_derivative_cost (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hF : ∀ v,|f v|≤1) (W : ActualP31CommonJet B f) :
    let Y:=actualP31CommonDerivative W
    AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)) ∧
      centralSource S c C T Y ∧
      sourceCost S T Y≤∫⁻ t,∫⁻ x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ / W.val t x)
        ∂weighted ρ∂logTime T := by
  intro Y
  let τ:=weighted ρ
  have hZ : vanishes S T Y := by
    filter_upwards [Comparison.ae_time T] with t ht
    filter_upwards [W.val_eq t ht,(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (W.zero t ht)] with x hx hz
    intro hw
    have he : W.val t x=0:=by rw [hx,hw,zero_mul]
    unfold Y actualP31CommonDerivative
    rw [hz he,map_zero,map_zero]
  refine ⟨eval_measurable _ (bivec_map_continuous pair.2.1.continuous) W.grad W.measurable_grad.aestronglyMeasurable,?_,?_⟩
  · filter_upwards [Comparison.ae_time T] with t ht
    apply ae_of_all
    intro x hx
    unfold Y actualP31CommonDerivative
    rw [(W.support t ht x hx).2,map_zero,map_zero]
  · rw [cost_real S B.hs hZ]
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    apply lintegral_mono_ae
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1,W.val_eq t ht,
      (Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (W.zero t ht)] with x hx hA hw hz
    have hS := (S.weight_bounded B.hs.le).1 x
    rcases (W.bounded t x).1.eq_or_lt with h0|h0
    · simp [h0.symm,hz h0.symm,Y,actualP31CommonDerivative,sphereBivector,bivector]
    · have hLe : W.val t x≤S.weight x := by
        rw [hw]
        refine mul_le_of_le_one_right hS ?_
        simpa only [commonScaleFactor,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF (S.scale t x/s)) 2
      exact ENNReal.ofReal_le_ofReal (div_le_div₀ (hA.2.2.1 _) (bivector_sq hn hx hA _) h0 hLe)

set_option maxHeartbeats 1500000 in
theorem actual_common_P31_before_transport_trace (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ x,|f x|≤1) (hsupp : ∀ x∉Icc c C,f x=0)
    {D : ℝ} (hDeriv : ∀ x,|deriv f x|≤D) (W : ActualP31CommonJet B f)
    (hFin:commonScaleGradientBudget B≠⊤) {r : ℝ} (hr:r∈Ioc 0 1) :
    let Y:=actualP31CommonDerivative W
    (∫⁻ t,∫⁻ x,‖s⁻¹ • integrateHeat (r*t) (weighted ρ) (Y t) x‖ₑ^2 ∂S.law∂logTime T)≤
      ENNReal.ofReal (transportConstant C*r^(2*Comparison.gainExponent))*
        (2*ENNReal.ofReal (commonBandLength c C)*
          ENNReal.ofReal (∑ i∈S.indices,S.c i*∫ x,componentFisherBase (S.component i) x∂weighted ρ)+
        8*ENNReal.ofReal (D^2)*commonScaleGradientBudget B) := by
  intro Y
  have hC := actual_common_P31_derivative_cost B hF W
  have hF' := actual_P31_common_jet_fisher_time B hf hfC hF hsupp hDeriv W
  have hTotal:=hC.2.2.trans hF'
  have hFinit : (2*ENNReal.ofReal (commonBandLength c C)*
          ENNReal.ofReal (∑ i∈S.indices,S.c i*∫ x,componentFisherBase (S.component i) x∂weighted ρ)+
        8*ENNReal.ofReal (D^2)*commonScaleGradientBudget B)≠⊤ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hFin
  exact (actual_M20_before_trace B hr hC.1 hC.2.1 (ne_top_of_le_ne_top hFinit hTotal)).trans
    (mul_le_mul_right hTotal _)

end YauGap.Recovery
