module

public import Gap.Angular.RankThreeMultiplierLength
public import Gap.Endpoint.PhysicalPhaseMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff ENNReal

/-- A scalar gradient multiplier on the whole round sphere acts on
the actual rank-three covariant tests with a dimension-free constant.
The gradient may be a weak first jet. -/
theorem round_gradient_multiplier_rankThree {n : ℕ} (hn : 0 < n) {t C : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) {dq : Amb n → Amb n} (hdq : MemLp dq 2 (round n))
    (hMul : ∀ Z : Amb n → ℝ, ContDiff ℝ ∞ Z →
      (∫ x,(Z x)^2*‖dq x‖^2 ∂round n) ≤ C*(∫ x,t⁻¹*(Z x)^2+‖gradS Z x‖^2 ∂round n))
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    (∫ x,‖dq x‖^2*‖Y x‖^2 ∂round n) ≤
      C*(∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂round n) := by
  let Z (_ : Amb n) : ℝ := 1
  have hZ : ContDiff ℝ ∞ Z := contDiff_const
  have hMul' := rankThree_local_multiplier_length hn ht hC univ hdq
    (fun hη _ => hMul _ hη) hZ (fun x hx => (hx (mem_univ x)).elim)
    hY hTan
  change (∫ x,(1:ℝ)^2*‖Y x‖^2*‖dq x‖^2 ∂round n) ≤
    C*(∫ x,(t⁻¹*(1:ℝ)^2+2*‖gradS Z x‖^2)*‖Y x‖^2+
      2*(1:ℝ)^2*rankThreeGradientSq Y x ∂round n) at hMul'
  have hD : ∀ x, gradS Z x = 0 := by intro x; simp [Z,gradS,gradient]
  have he : (fun x => ‖dq x‖^2*‖Y x‖^2) = (fun x => ‖Y x‖^2*‖dq x‖^2) :=
    funext fun _ => mul_comm _ _
  rw [he]
  simpa only [one_pow,one_mul,hD,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_one]
    using hMul'

end YauGap.Endpoint
