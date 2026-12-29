module
public import R532.ActualWWLocalBudget

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The real cover cost, exact terminal degree and local
refinement cost fit the literal three-way theorem. -/
theorem ww_actual_broad_scalar_budget {n w k:ℕ}{s η θ J A K₀ Jbucket angleCost:ℝ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(hη:0 ≤ η)(hθ:0 ≤ θ)(hJ:1440 ≤ J)
    (hA:0 ≤ A)(hAupper:A ≤ J^4*(delta n)^(-θ))
    (hk:0 < k)(hBucket:0 < Jbucket)(hBucket1:Jbucket ≤ J^2)
    (hK:K₀=(delta n)^(-s))(hKlo:K₀ ≤ Jbucket*k)(hKhi:(k:ℝ) ≤ K₀)
    (hW:(delta w)^(-1:ℝ) ≤ J)
    (hAngle:1 ≤ angleCost)(hAngle1:angleCost ≤ J*(delta n)^(-θ))
    (hCoeff:J^5*(delta n)^(η-θ) ≤ 1)
    (hDegree:J^4*(delta n)^η ≤ 1)
    (hCover:J^7*(delta n)^(η-2*θ) ≤ 1):
    A*J ≤ (delta (n+w))^(-η) ∧
    J*(delta (n+w))^(-s+η) ≤ (k:ℝ) ∧ (k:ℝ) ≤ (delta (n+w))^(-s-η) ∧
    J*(delta (n+w))^η*(4*A)*angleCost^s ≤ 1:=by
  have hd:=delta_pos n
  have hw:=delta_pos w
  have hJ0:0 < J:=by linarith
  have hJ1:1 ≤ J:=by linarith
  have hηpow:0 < (delta n)^η:=Real.rpow_pos_of_pos hd _
  have hC₁:J^5*(delta n)^(-θ) ≤ (delta n)^(-η):=by
    rw[show -θ=η-θ+(-η) by ring,Real.rpow_add hd]
    calc
      _=(J^5*(delta n)^(η-θ))*(delta n)^(-η):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity [delta_pos n]) hCoeff
  have hDcoef:0 ≤ J^4*(delta n)^η:=by positivity
  have hW':(delta w)^(-s+η) ≤ J:=
    (Real.rpow_le_rpow_of_exponent_ge hw (delta_le_one w) (by linarith: -1 ≤ -s+η)).trans hW
  have hD: J*(delta (n+w))^(-s+η)*Jbucket ≤ K₀:=by
    rw[delta_add,Real.mul_rpow hd.le hw.le,Real.rpow_add hd,hK]
    calc
      _ ≤ J*((delta n)^(-s)*(delta n)^η*J)*(J^2):=by gcongr
      _=(J^4*(delta n)^η)*(delta n)^(-s):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity [delta_pos n]) hDegree
  have hA1:angleCost^s ≤ angleCost:=(Real.rpow_le_rpow_of_exponent_le hAngle hs1).trans_eq (Real.rpow_one _)
  have hdw:(delta (n+w))^η ≤ (delta n)^η:=Real.rpow_le_rpow (delta_pos _).le (delta_add_le_left _ _) hη
  refine ⟨?_,(le_of_mul_le_mul_right (hD.trans hKlo |>.trans_eq (by ring)) hBucket),?_,?_⟩
  · calc
      _ ≤ (J^4*(delta n)^(-θ))*J:=mul_le_mul_of_nonneg_right hAupper hJ0.le
      _=J^5*(delta n)^(-θ):=by ring
      _≤(delta n)^(-η):=hC₁
      _≤_:=Real.rpow_le_rpow_of_nonpos (delta_pos _) (delta_add_le_left _ _) (by linarith)
  · rw[hK] at hKhi
    refine hKhi.trans ?_
    calc
      _≤(delta n)^(-s-η):=Real.rpow_le_rpow_of_exponent_ge hd (delta_le_one n) (by linarith)
      _≤_:=Real.rpow_le_rpow_of_nonpos (delta_pos _) (delta_add_le_left _ _) (by linarith)
  · calc
      _≤J*(delta n)^η*(J*(J^4*(delta n)^(-θ)))*(J*(delta n)^(-θ)):=by
        gcongr
        all_goals first | linarith | exact hA1.trans hAngle1
      _=J^7*((delta n)^η*((delta n)^(-θ)*(delta n)^(-θ))):=by ring
      _=J^7*(delta n)^(η-2*θ):=by rw[←Real.rpow_add hd,←Real.rpow_add hd];congr 1;ring
      _≤1:=hCover

end
end R532.OS29
