module
public import Gap.Recovery.Section10.ActualPhaseShortMultiplier

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

theorem roundFieldCost_shorter {n:ℕ}(hn:0<n){t l:ℝ}(hl:0<l)(hlt:l≤t)
    {Y:Amb n→Amb n}(hY:ContDiff ℝ ∞ Y):
    roundFieldCost n t Y≤roundFieldCost n l Y:=by
  unfold roundFieldCost
  have hD:=RankOne.cont_hsSq hY
  apply integral_mono
    ((isotropic_round_stress hn).integrable ((continuous_const.mul (hY.continuous.norm.pow 2)).add hD))
    ((isotropic_round_stress hn).integrable ((continuous_const.mul (hY.continuous.norm.pow 2)).add hD))
  intro x
  exact add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hl hlt) (sq_nonneg _)) le_rfl

theorem rankThreeCost_shorter {n:ℕ}(hn:0<n){t l:ℝ}(hl:0<l)(hlt:l≤t)
    {Y:Amb n→RankThree n}(hY:ContDiff ℝ ∞ Y):
    (∫x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n)≤
      (∫x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=by
  have hD:=rankThreeGradientSq_continuous hY
  apply integral_mono
    ((isotropic_round_stress hn).integrable ((continuous_const.mul (hY.continuous.norm.pow 2)).add hD))
    ((isotropic_round_stress hn).integrable ((continuous_const.mul (hY.continuous.norm.pow 2)).add hD))
  intro x
  exact add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hl hlt) (sq_nonneg _)) le_rfl

end YauGap.Recovery
