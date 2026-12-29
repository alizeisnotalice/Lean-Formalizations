module
public import R532.ActualWWRecursiveReceiver
public import R532.ActualWWGlobalNormalizedFactors

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem ww_actual_recur_factor {cbase J q d R e r Q U:ℝ}
    (hc:0 ≤ cbase)(hJ:1≤J)(hd:0<d)(hR:0<R)(he:0≤e)
    (hQ:0≤Q)(hRatio:d/R≤r)(hRatio0:0≤r)
    (hRec:cbase*J^(-q)*R^e*Q≤U):
    cbase*J^(-q)*(d^e/r^e)*Q≤U:=by
  have hPow: d^e/r^e ≤ R^e:=by
    by_cases hr:r=0
    · simp[hr] at hRatio
      exact False.elim ((not_le_of_gt (div_pos hd hR)) hRatio)
    · have hrp:0<r:=lt_of_le_of_ne hRatio0 (Ne.symm hr)
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hrp _)).2
      rw[←Real.mul_rpow hR.le hrp.le]
      apply Real.rpow_le_rpow hd.le _ he
      exact (div_le_iff₀ hR).mp hRatio |>.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) hQ).trans hRec

/-- Same-scale numerical comparison only (Q=1). The genuine
case A/narrow receiver supplies the actual geometric bound. -/
theorem ww_actual_A_coefficient {J α d R cbase q p e F:ℝ}
    (hJ:1≤J)(hα:0<α)(hd:0<d)(hR:0<R)(hc:0≤cbase)(hF:0≤F)
    (hEq:d=R*α)(hF':F≤J^p)(hLoss:J^(q+p+1)*α^e≤1):
    (J*cbase*d^e)*F≤cbase*J^(-q)*R^e:=by
  have hJ0:0<J:=zero_lt_one.trans_le hJ
  calc
    _ ≤ (J*cbase*d^e)*J^p:=mul_le_mul_of_nonneg_left hF' (by positivity)
    _ = (cbase*J^(-q)*R^e)*(J^(q+p+1)*α^e):=by
      rw[hEq,Real.mul_rpow hR.le hα.le]
      have HH:J^(-q)*J^(q+p+1)=J^p*J:=by rw[←Real.rpow_add hJ0,show -q+(q+p+1)=p+1 by ring,Real.rpow_add hJ0,Real.rpow_one]
      rw[show cbase*J^(-q)*R^e*(J^(q+p+1)*α^e)=cbase*R^e*(J^(-q)*J^(q+p+1))*α^e by ring,HH];ring
    _ ≤ _:=mul_le_of_le_one_right (by positivity) hLoss

/-- All recursive B/C constants use the exact same internal
induction exponent. Only the output coefficient reserves the
additional suffix power. -/
theorem ww_actual_recur_BC {i M:ℕ}{t η β e L c C K B J r C' B' Γ' ρ' reserve:ℝ}
    (h:WWGridInternalAt i t η β e L c)(hc:0≤c)(hL:1≤L)
    (hC:1≤C)(hK:1≤K)(hB:1≤B)(hJ:1≤J)
    (hC':1≤C')(hB':1≤B')(hΓ':1≤Γ')
    (hρ':delta i≤ρ')(hρcap:ρ'≤(delta i)^η)
    (hBudget:C'^4*315*B'≤J^r*B)
    (hReserve:0≤reserve)(hReserve':reserve≤(delta i)^(e/2))
    (hM:0<M)(D:NiceConfig i 0 1 C' M)
    (hKT:wwPointKT (delta i) t 315 D.P)
    (hRow:∀p∈D.P,wwRowKT (delta i) (min t (2-t)) Γ' (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ' (delta i) β B' (D.rows p)):
    (c*(C^4*K*B)^(-L)*K*J^(-r*L)*reserve)*(delta i)^(e/2)*
      wwIncidenceQuantity (delta i) t Γ' M D.P.card ≤ D.U.card:=by
  have H:=ww_actual_recur_K h hc hL hC hK hB hJ hC' (by norm_num:1≤(315:ℝ)) hB' hΓ' hρ' hρcap hBudget hM D hKT hRow hCoarse
  have hPow:reserve*(delta i)^(e/2)≤(delta i)^e:=by
    refine (mul_le_mul_of_nonneg_right hReserve' (Real.rpow_nonneg (delta_pos _).le _)).trans_eq ?_
    rw[←Real.rpow_add (delta_pos _)]; congr 1; ring
  calc
    _=(c*(C^4*K*B)^(-L)*K*J^(-r*L))*(reserve*(delta i)^(e/2))*wwIncidenceQuantity (delta i) t Γ' M D.P.card:=by ring
    _ ≤ _:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (wwIncidenceQuantity_nonneg (Nat.cast_nonneg _))).trans H

end
end R532.OS29
