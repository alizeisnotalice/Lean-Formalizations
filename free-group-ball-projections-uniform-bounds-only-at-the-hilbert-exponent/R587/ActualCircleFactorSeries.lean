module
public import R587.ActualCircleSignedCoefficients
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def circleFactorTimeTerm (u:unitary A)(δ α:ℝ)(j:CircleExponentIndex):C(Circle,A):=
  ⟨fun z=>(circleSignedCoeff δ α j*circleMode (circleSignedDegree j:ℤ) z)•((u^circleSignedExponent j:unitary A):A),
    (continuous_const.mul (circleMode (circleSignedDegree j:ℤ)).continuous).smul continuous_const⟩

theorem circleFactorTimeTerm_norm (u:unitary A)(δ α:ℝ)(j:CircleExponentIndex):
    ‖circleFactorTimeTerm u δ α j‖≤‖circleSignedCoeff δ α j‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  change ‖(circleSignedCoeff δ α j*circleMode (circleSignedDegree j:ℤ) z)•((u^circleSignedExponent j:unitary A):A)‖≤_
  rw [norm_smul,norm_mul,circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow,mul_one]
  simpa using mul_le_mul_of_nonneg_left (CStarRing.norm_coe_unitary_le_one _) (norm_nonneg _)

theorem circleFactorTimeTerm_abs (u:unitary A)(δ α:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    Summable (fun j=>‖circleFactorTimeTerm u δ α j‖):=
  (circleSignedCoeff_abs_summable δ α hδ hδ1).of_nonneg_of_le (fun _=>norm_nonneg _) (circleFactorTimeTerm_norm u δ α)

def circleFactorTime (u:unitary A)(δ α:ℝ):C(Circle,A):=∑'j,circleFactorTimeTerm u δ α j

theorem circleFactorTime_hasSum (u:unitary A)(δ α:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    HasSum (circleFactorTimeTerm u δ α) (circleFactorTime u δ α):=
  (circleFactorTimeTerm_abs u δ α hδ hδ1).of_norm.hasSum

theorem circleMode_exp_nat (m:ℕ)(t:ℝ):
    circleMode (m:ℤ) (Circle.exp t)=toeplitzPhase t^m:=by
  rw [circleMode_apply,zpow_natCast,Circle.coe_exp,toeplitzPhase,mul_comm]

theorem circleFactorTime_angle (u:unitary A)(δ α t:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    circleFactorTime u δ α (Circle.exp t)=actualCircleFactor u δ (t-α) hδ hδ1:=by
  have H:=(circleSignedWaveTerm_hasSum δ α t hδ hδ1).map
    (unitaryCircleCFC u).toAddMonoidHom (unitaryCircleCFC_continuous u)
  have H':=(circleFactorTime_hasSum u δ α hδ hδ1).mapL (ContinuousMap.evalCLM ℂ (Circle.exp t))
  have he:∀j:CircleExponentIndex,unitaryCircleCFC u (circleSignedWaveTerm δ α t j)=
      circleFactorTimeTerm u δ α j (Circle.exp t):=by
    intro j
    unfold circleSignedWaveTerm
    rw [map_smul,unitaryCircleCFC_mode]
    change _ = (circleSignedCoeff δ α j*circleMode (circleSignedDegree j:ℤ) (Circle.exp t))•((u^circleSignedExponent j:unitary A):A)
    rw [circleMode_exp_nat]
  change HasSum (fun j=>unitaryCircleCFC u (circleSignedWaveTerm δ α t j))
    (actualCircleFactor u δ (t-α) hδ hδ1) at H
  simp_rw [he] at H
  exact H'.unique H

end R587
