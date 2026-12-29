module
public import R532.ActualRWProp46Controls

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwProp46Minimum (P M δ:ℝ):ℝ:= min (P*M) (min (Real.sqrt P*M*Real.sqrt M) (M/δ))

theorem rwProp46_minimum_nonnegative {P M δ:ℝ}(hP:0≤ P)(hM:0≤ M)(hδ:0≤δ):
    0≤ rwProp46Minimum P M δ:= by unfold rwProp46Minimum;positivity

theorem rwProp46_central_finish {δ η P M Q T C c:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hη:0<η)
    (hP:0< P)(hM:0< M)(hQ:0< Q)(hCQ:Q≤δ^(-η))(hC:0< C)(hc:0< c)
    (hc1:c≤1)(hc2:c*Real.sqrt C≤1)
    (hAlt:P*M/Q≤ T ∨ M/(Q*δ^(1-2*η))≤ T ∨ Real.sqrt P*M*Real.sqrt M/(Q*Real.sqrt (C*Q*δ^(-5*η)))≤ T):
    c*δ^(4*η)*rwProp46Minimum P M δ≤ T:= by
  have hmin:0≤ rwProp46Minimum P M δ:= rwProp46_minimum_nonnegative hP.le hM.le hδ.le
  have hpow:δ^(4*η)≤δ^η:= Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hpow₃:δ^(4*η)≤δ^(3*η):= Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hCroot:0< Real.sqrt C:= Real.sqrt_pos.2 hC
  rcases hAlt with h|h|h
  · refine le_trans ?_ h
    apply (le_div_iff₀ hQ).2
    have hMul:c*δ^(4*η)≤δ^(4*η):=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hδ.le (4*η))
    have HH:=hMul.trans hpow
    have hD:rwProp46Minimum P M δ≤ P*M:= min_le_left _ _
    calc
      _≤δ^η*(P*M)*δ^(-η):= by gcongr
      _= P*M:= by
        rw [mul_comm (δ^η) (P*M),mul_assoc,←Real.rpow_add hδ,add_neg_cancel,Real.rpow_zero,mul_one]
  · refine le_trans ?_ h
    apply (le_div_iff₀ (mul_pos hQ (Real.rpow_pos_of_pos hδ _))).2
    have hMul:c*δ^(4*η)≤δ^(4*η):=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hδ.le (4*η))
    have HH:=hMul.trans hpow₃
    have hD:rwProp46Minimum P M δ≤ M/δ:=(min_le_right _ _).trans (min_le_right _ _)
    calc
      _≤δ^(3*η)*(M/δ)*(δ^(-η)*δ^(1-2*η)):= by gcongr
      _= M:= by
        rw [←Real.rpow_add hδ,mul_comm (δ^(3*η)) (M/δ),mul_assoc,←Real.rpow_add hδ,
          show 3*η+(-η+(1-2*η))=1 by ring,Real.rpow_one]
        exact div_mul_cancel₀ _ hδ.ne'
  · refine le_trans ?_ h
    have hD:rwProp46Minimum P M δ≤ Real.sqrt P*M*Real.sqrt M:=(min_le_right _ _).trans (min_le_left _ _)
    have hDen:0< Q*Real.sqrt (C*Q*δ^(-5*η)):= mul_pos hQ (Real.sqrt_pos.2 (by positivity))
    have hB:Q*Real.sqrt (C*Q*δ^(-5*η))≤ Real.sqrt C*δ^(-4*η):= by
      calc
        _≤δ^(-η)*Real.sqrt (C*δ^(-η)*δ^(-5*η)):= by gcongr
        _= Real.sqrt C*δ^(-4*η):= by
          rw [mul_assoc C,←Real.rpow_add hδ,Real.sqrt_mul hC.le,Real.sqrt_eq_rpow (δ^(-η+-5*η)),←Real.rpow_mul hδ.le]
          rw [mul_comm (δ^(-η)),mul_assoc,←Real.rpow_add hδ,show (-η+-5*η)*(1/2)+-η=-4*η by ring]
    apply (le_div_iff₀ hDen).2
    calc
      _≤ c*δ^(4*η)*(Real.sqrt P*M*Real.sqrt M)*(Real.sqrt C*δ^(-4*η)):= by gcongr
      _=(c*Real.sqrt C)*(Real.sqrt P*M*Real.sqrt M):= by
        rw [show c*δ^(4*η)*(Real.sqrt P*M*Real.sqrt M)*(Real.sqrt C*δ^(-4*η))=
          (c*Real.sqrt C)*(Real.sqrt P*M*Real.sqrt M)*(δ^(4*η)*δ^(-4*η)) by ring,←Real.rpow_add hδ,
          show 4*η+-4*η=0 by ring,Real.rpow_zero,mul_one]
      _≤ _:= by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤ Real.sqrt P*M*Real.sqrt M)

end
end R532
