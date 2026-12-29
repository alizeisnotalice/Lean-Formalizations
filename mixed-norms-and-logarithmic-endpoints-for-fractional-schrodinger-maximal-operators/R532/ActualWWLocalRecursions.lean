module
public import R532.ActualWWBroadBudgets

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem ww_actual_recursive_plain_bound {i M:ℕ}{t η β e L c C K B J C' B' Γ' ρ':ℝ}
    (h:WWGridInternalAt i t η β e L c)(hc:0 ≤ c)(hL:1 ≤ L)
    (hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hJ:1 ≤ J)
    (hC':1 ≤ C')(hC'1:C' ≤ J)(hB':1 ≤ B')(hB'1:B' ≤ J^20*B)
    (hρ':delta i ≤ ρ')(hρcap:ρ' ≤ (delta i)^η)
    (hM:0 < M)(D:NiceConfig i 0 1 C' M)
    (hKT:wwPointKT (delta i) t K D.P)
    (hRow:∀p ∈ D.P,wwRowKT (delta i) (min t (2-t)) Γ' (D.rows p))
    (hCoarse:∀p ∈ D.P,wwRowCoarse ρ' (delta i) β B' (D.rows p)):
    c*(C^4*K*B)^(-L)*J^(-(30*L))*(delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card ≤ D.U.card:=by
  have hΓ:=ww_actual_row_gamma_one D hM hRow
  have hBudget:C'^4*K*B' ≤ J^(30:ℝ)*(C^4*K*B):=by
    have hJ0:0 < J:=zero_lt_one.trans_le hJ
    have hC4:1≤C^4:=one_le_pow₀ hC
    have H: J^24≤J^(30:ℝ):=by rw[←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
    calc
      _ ≤ J^4*K*(J^20*B):=by gcongr
      _ = J^24*(K*B):=by ring
      _ ≤ J^(30:ℝ)*(C^4*(K*B)):=mul_le_mul H (by simpa using mul_le_mul_of_nonneg_right hC4 (by positivity:0≤K*B)) (by positivity) (by positivity)
      _=_:=by ring
  rw[show -(30*L)=-30*L by ring]
  exact ww_actual_recur_plain h hc (zero_le_one.trans hL) hC hK hB hJ hC' hK hB' hΓ hρ' hρcap hBudget hM D hKT hRow hCoarse

theorem ww_actual_recursive_K_bound {i M:ℕ}{t η β e L c C K B J C' B' Γ' ρ' reserve:ℝ}
    (h:WWGridInternalAt i t η β e L c)(hc:0 ≤ c)(hL:1 ≤ L)
    (hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hJ:315 ≤ J)
    (hC':1 ≤ C')(hC'1:C' ≤ J)(hB':1 ≤ B')(hB'1:B' ≤ J^20*B)
    (hρ':delta i ≤ ρ')(hρcap:ρ' ≤ (delta i)^η)
    (hReserve:0 ≤ reserve)(hReserve':reserve ≤ (delta i)^(e/2))
    (hM:0 < M)(D:NiceConfig i 0 1 C' M)
    (hKT:wwPointKT (delta i) t 315 D.P)
    (hRow:∀p ∈ D.P,wwRowKT (delta i) (min t (2-t)) Γ' (D.rows p))
    (hCoarse:∀p ∈ D.P,wwRowCoarse ρ' (delta i) β B' (D.rows p)):
    (c*(C^4*K*B)^(-L)*K*J^(-(30*L))*reserve)*(delta i)^(e/2)*wwIncidenceQuantity (delta i) t Γ' M D.P.card ≤ D.U.card:=by
  have hΓ:=ww_actual_row_gamma_one D hM hRow
  have hJ1:1 ≤ J:=by linarith
  have hBudget:C'^4*315*B' ≤ J^(30:ℝ)*B:=by
    calc
      _ ≤ J^4*J*(J^20*B):=by gcongr
      _=J^25*B:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (by rw[←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)) (by positivity)
  rw[show -(30*L)=-30*L by ring]
  exact ww_actual_recur_BC h hc hL hC hK hB hJ1 hC' hB' hΓ hρ' hρcap hBudget hReserve hReserve' hM D hKT hRow hCoarse

/-- Real loss of exactly j suffix levels, expressed on the
common fine mesh; no substitution of the full fine scale. -/
theorem ww_actual_suffix_reserve {l n j:ℕ}{η e:ℝ}(hj:j ≤ n)(he:0 ≤ e)
    (hScale:delta j ≤ (delta n)^(Real.sqrt η/2)):
    (delta (l+n))^(e/2)*(delta n)^(-Real.sqrt η*e/4) ≤ (delta (l+(n-j)))^(e/2):=by
  have H:=Real.rpow_le_rpow (delta_pos j).le hScale (show 0≤e/2 by linarith)
  rw[←Real.rpow_mul (delta_pos n).le] at H
  have hPow:(delta n)^(-Real.sqrt η*e/4)*(delta j)^(e/2)≤1:=by
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (delta_pos _).le _)).trans_eq ?_
    rw[←Real.rpow_add (delta_pos n),show -Real.sqrt η*e/4+(Real.sqrt η/2)*(e/2)=0 by ring,Real.rpow_zero]
  have hh:l+n=l+(n-j)+j:=by omega
  conv_lhs => rw[hh,delta_add,Real.mul_rpow (delta_pos _).le (delta_pos _).le]
  calc
    _=(delta (l+(n-j)))^(e/2)*((delta n)^(-Real.sqrt η*e/4)*(delta j)^(e/2)):=by ring
    _≤_:=mul_le_of_le_one_right (by positivity [delta_pos (l+(n-j))]) hPow

end
end R532.OS29
