module
public import Gap.Recovery.ActualPhaseMajorantPositive
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
variable {n:ℕ}
set_option maxHeartbeats 1600000
theorem phase_reciprocal_integrable
    {ζ m Y:Amb n→ℝ}{g:Amb n→Amb n}
    (hζ:Measurable ζ)(hm:Measurable m)(hY:ContDiff ℝ ∞ Y)
    (hG:MemLp g 2 (round n))
    (hζB:∀ᵐ x∂round n,ζ x∈Icc 0 1)(hmB:∀ᵐx∂round n,1≤m x):
    Integrable (fun x=>ζ x^2*‖g x‖^2/(m x)^2*Y x^2) (round n):=by
  obtain ⟨C,hC⟩:=norm_ae_bounded_round (round_support n) hY.continuous.continuousOn
  let D:=max C 0
  have hD:0≤D:=le_max_right _ _
  let A x:=ζ x^2/(m x)^2*Y x^2
  have hAm:Measurable A:=((hζ.pow_const 2).div (hm.pow_const 2)).mul (hY.continuous.measurable.pow_const 2)
  have hAb:∀ᵐx∂round n,‖A x‖≤D^2:=by
    filter_upwards [hζB,hmB,hC] with x hx hy hz
    change ‖ζ x^2/(m x)^2*Y x^2‖≤D^2
    have hm₂:1≤(m x)^2:=by nlinarith only [hy,sq_nonneg (m x-1)]
    have hζ₂:ζ x^2≤1:=pow_le_one₀ hx.1 hx.2
    have hA:ζ x^2/(m x)^2≤1:=(div_le_one (by positivity)).mpr (hζ₂.trans hm₂)
    have hY₂:Y x^2≤D^2:=by
      rw [Real.norm_eq_abs] at hz
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz.trans (le_max_left _ _)) 2
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (sq_nonneg _) hA).trans hY₂
  have hI := (hG.integrable_norm_pow (p:=2) (by norm_num)).mul_bdd hAm.aestronglyMeasurable hAb
  exact hI.congr (Eventually.of_forall fun x=>by dsimp [A];ring)
end YauGap.Recovery
