module
public import Gap.Endpoint.PhaseLeadingSplitBudget
public import Gap.Endpoint.TangentMultiplier
public import Gap.Selection.CovariantHeatJetNorm
public import Gap.Selection.RankThreeTangentDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- A multiplier bound at t transfers to every positive shorter scale l. -/
theorem shorter_scalar_multiplier {n:ℕ}(hn:0<n){t l C:ℝ}
    (hl:0<l)(hlt:l≤t)(hC:0≤C){d:Amb n→Amb n}
    (hMul:∀η:Amb n→ℝ,ContDiff ℝ ∞ η→
      (∫x,η x^2*‖d x‖^2∂round n)≤C*(∫x,t⁻¹*η x^2+‖gradS η x‖^2∂round n)):
    ∀η:Amb n→ℝ,ContDiff ℝ ∞ η→
      (∫x,η x^2*‖d x‖^2∂round n)≤C*(∫x,l⁻¹*η x^2+‖gradS η x‖^2∂round n):=by
  intro η hη
  apply (hMul η hη).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply integral_mono
    ((isotropic_round_stress hn).integrable ((continuous_const.mul (hη.continuous.pow 2)).add ((contDiff_gradS hη).continuous.norm.pow 2)))
  · exact (isotropic_round_stress hn).integrable ((continuous_const.mul (hη.continuous.pow 2)).add ((contDiff_gradS hη).continuous.norm.pow 2))
  · intro x
    change t⁻¹*η x^2+‖gradS η x‖^2≤l⁻¹*η x^2+‖gradS η x‖^2
    exact add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hl hlt) (sq_nonneg _)) le_rfl

/-- The actual full rank-three jet is controlled by the covariant norm
with the same dimension-independent factor as the localized jet. -/
theorem rankThree_tangent_jet_upper {n:ℕ}(hn:0<n){t:ℝ}(ht:0<t)(ht₁:t≤1)
    (Y:SmoothRankThreeFields n)(hY:TangentRankThree Y.val):
    ‖rankThreeSobolevJet n t Y‖^2≤10*(∫x,rankThreeGradientSq Y.val x+t⁻¹*‖Y.val x‖^2∂round n):=by
  rw [rankThreeSobolevJet_normSq_integral,←integral_const_mul]
  apply integral_mono_ae (rankThreeScaledFullJet_normSq_integrable t Y)
  · exact ((Smoothing.round_param n).integrable
      ((rankThreeGradientSq_continuous (smoothRankThree Y)).add
        (continuous_const.mul ((smoothRankThree Y).continuous.norm.pow 2)))).const_mul _
  · filter_upwards [round_support n] with x hx
    have h:=(rankThreeScaledCutJet_covariant hn (smoothRankThree Y) hY ht ht₁ (fun _=>1) hx).2
    simpa only [rankThreeScaledFullJet,one_pow,one_mul] using h

end YauGap.Recovery
