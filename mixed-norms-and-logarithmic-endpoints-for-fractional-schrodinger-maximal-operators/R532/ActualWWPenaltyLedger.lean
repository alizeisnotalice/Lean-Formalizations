module
public import R532.ActualWWInternalInduction
public import R532.ActualWWLossLedger

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem ww_actual_penalty_compare {P P' J L r:ℝ}(hP:0 < P)(hP':0 < P')(hJ:1 ≤ J)(hL:0 ≤ L)
    (hBudget:P' ≤ J^r*P):
    P^(-L)*J^(-r*L) ≤ P'^(-L):=by
  have H:=Real.rpow_le_rpow_of_nonpos hP' hBudget (by linarith : -L ≤ 0)
  rw[Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans hJ) _) hP.le,
    ←Real.rpow_mul (zero_le_one.trans hJ)] at H
  convert H using 1 <;> ring

theorem ww_actual_penalty_compare_K {C K B P' J L r:ℝ}(hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hP':0 < P')(hJ:1 ≤ J)(hL:1 ≤ L)
    (hBudget:P' ≤ J^r*B):
    (C^4*K*B)^(-L)*K*J^(-r*L) ≤ P'^(-L):=by
  have hKp:0 < K:=zero_lt_one.trans_le hK
  have hBp:0 < B:=zero_lt_one.trans_le hB
  have hPow:(C^4*K*B)^(-L) ≤ (K*B)^(-L):=by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    calc
      K*B=1*(K*B):=by ring
      _ ≤ C^4*(K*B):=mul_le_mul_of_nonneg_right (one_le_pow₀ hC) (by positivity)
      _=_:=by ring
  have hKB:(K*B)^(-L)*K ≤ B^(-L):=by
    rw[Real.mul_rpow hKp.le hBp.le]
    have H:K^(-L)*K=K^(1-L):=by
      have H':=Real.rpow_add hKp (-L) 1
      rw[Real.rpow_one,show -L+1=1-L by ring] at H'
      exact H'.symm
    rw[show K^(-L)*B^(-L)*K=(K^(-L)*K)*B^(-L) by ring,H]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith)) (Real.rpow_nonneg hBp.le _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hPow hKp.le).trans hKB)
    (Real.rpow_nonneg (zero_le_one.trans hJ) _)).trans (ww_actual_penalty_compare hBp hP' hJ (zero_le_one.trans hL) hBudget)

theorem ww_actual_gain_power {α J ζ r e:ℝ}(hα:0 < α)(hα1:α ≤ 1)(hJ:J=α^(-ζ))
    (hBudget:ζ*r ≤ e):
    J^r*α^e ≤ 1:=by
  rw[hJ,←Real.rpow_mul hα.le,←Real.rpow_add hα]
  exact Real.rpow_le_one hα.le hα1 (by linarith)

theorem ww_actual_gain_transport {d R c J q p e Q U:ℝ}
    (hd:0 < d)(hR:0 < R)(hc:0 ≤ c)(hJ:1 ≤ J)(hQ:0 ≤ Q)(hU:0 ≤ U)
    (hBudget:J^(q+p+1)*(d/R)^e ≤ 1)
    (hStep:c*J^(-q)*R^e*Q ≤ J^p*U):
    J*c*d^e*Q ≤ U:=by
  have hJp:0 < J:=zero_lt_one.trans_le hJ
  have hRpow:0 < R^e:=Real.rpow_pos_of_pos hR _
  have hJq:0 < J^(-q):=Real.rpow_pos_of_pos hJp _
  have hPower: (J*c*d^e)*J^p ≤ c*J^(-q)*R^e:=by
    have H:=mul_le_mul_of_nonneg_left hBudget (show 0 ≤ c*J^(-q)*R^e by positivity)
    rw[Real.div_rpow hd.le hR.le] at H
    have he:c*J^(-q)*R^e*(J^(q+p+1)*(d^e/R^e))=J*c*d^e*J^p:=by
      rw[show c*J^(-q)*R^e*(J^(q+p+1)*(d^e/R^e))=c*(J^(-q)*J^(q+p+1))*d^e by field_simp[hRpow.ne'] <;> ring,
        ←Real.rpow_add hJp,show -q+(q+p+1)=p+1 by ring,Real.rpow_add hJp,Real.rpow_one];ring
    rw[he,mul_one] at H
    exact H
  apply (le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hJp p))
  calc
    _=(J*c*d^e*J^p)*Q:=by ring
    _ ≤ (c*J^(-q)*R^e)*Q:=mul_le_mul_of_nonneg_right hPower hQ
    _ ≤ _:=hStep.trans_eq (by ring)

end
end R532.OS29
