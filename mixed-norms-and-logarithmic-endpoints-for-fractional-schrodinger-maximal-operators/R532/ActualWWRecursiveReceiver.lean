module
public import R532.ActualWWPenaltyLedger
public import R532.ActualWWGlobalRecursive

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem ww_actual_row_gamma_one {n M:ℕ}{s A C β Γ:ℝ}(D:NiceConfig n s A C M)(hM:0 < M)
    (hRow:∀p∈D.P,wwRowKT (delta n) β Γ (D.rows p)):1 ≤ Γ:=by
  obtain ⟨p,hp⟩:=D.P_pos
  obtain ⟨T,hT⟩:=Finset.card_pos.mp (by rw[D.row_card p hp];exact hM)
  have H:=hRow p hp (gridX (delta n) T) (delta n) le_rfl
  rw[div_self (delta_pos _).ne',Real.one_rpow,mul_one] at H
  have H':T∈(D.rows p).filter (fun z=>|gridX (delta n) z-gridX (delta n) T| ≤ delta n):=
    Finset.mem_filter.mpr ⟨hT,by simp[(delta_pos n).le]⟩
  exact (by exact_mod_cast Finset.card_pos.mpr ⟨T,H'⟩ : (1:ℝ) ≤ _).trans H

theorem ww_actual_recur_plain {i M:ℕ}{t η β₀ e L c C K B J r C' K' B' Γ' ρ':ℝ}
    (h:WWGridInternalAt i t η β₀ e L c)(hc:0 ≤ c)(hL:0 ≤ L)
    (hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hJ:1 ≤ J)
    (hC':1 ≤ C')(hK':1 ≤ K')(hB':1 ≤ B')(hΓ':1 ≤ Γ')
    (hρ':delta i ≤ ρ')(hρcap:ρ' ≤ (delta i)^η)
    (hBudget:C'^4*K'*B' ≤ J^r*(C^4*K*B))
    (hM:0 < M)(D:NiceConfig i 0 1 C' M)
    (hKT:wwPointKT (delta i) t K' D.P)
    (hRow:∀p∈D.P,wwRowKT (delta i) (min t (2-t)) Γ' (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ' (delta i) β₀ B' (D.rows p)):
    c*(C^4*K*B)^(-L)*J^(-r*L)*(delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card ≤ D.U.card:=by
  have hComp:=ww_actual_penalty_compare (show 0 < C^4*K*B by positivity) (show 0 < C'^4*K'*B' by positivity) hJ hL hBudget
  have HH:=h C' K' B' Γ' ρ' hC' hK' hB' hΓ' hρ' hρcap M hM D hKT hRow hCoarse
  have hNon:0 ≤ (delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card:=
    mul_nonneg (Real.rpow_nonneg (delta_pos _).le _) (wwIncidenceQuantity_nonneg (Nat.cast_nonneg _))
  have H':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hComp hc) hNon
  calc
    _=c*((C^4*K*B)^(-L)*J^(-r*L))*((delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card):=by ring
    _ ≤ _:=H'.trans ((by ring_nf : c*(C'^4*K'*B')^(-L)*((delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card)=
      c*(delta i)^e*(C'^4*K'*B')^(-L)*wwIncidenceQuantity (delta i) t Γ' M D.P.card).le.trans HH)

theorem ww_actual_recur_K {i M:ℕ}{t η β₀ e L c C K B J r C' K' B' Γ' ρ':ℝ}
    (h:WWGridInternalAt i t η β₀ e L c)(hc:0 ≤ c)(hL:1 ≤ L)
    (hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hJ:1 ≤ J)
    (hC':1 ≤ C')(hK':1 ≤ K')(hB':1 ≤ B')(hΓ':1 ≤ Γ')
    (hρ':delta i ≤ ρ')(hρcap:ρ' ≤ (delta i)^η)
    (hBudget:C'^4*K'*B' ≤ J^r*B)
    (hM:0 < M)(D:NiceConfig i 0 1 C' M)
    (hKT:wwPointKT (delta i) t K' D.P)
    (hRow:∀p∈D.P,wwRowKT (delta i) (min t (2-t)) Γ' (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ' (delta i) β₀ B' (D.rows p)):
    c*(C^4*K*B)^(-L)*K*J^(-r*L)*(delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card ≤ D.U.card:=by
  have hComp:=ww_actual_penalty_compare_K hC hK hB (show 0 < C'^4*K'*B' by positivity) hJ hL hBudget
  have HH:=h C' K' B' Γ' ρ' hC' hK' hB' hΓ' hρ' hρcap M hM D hKT hRow hCoarse
  have hNon:0 ≤ (delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card:=
    mul_nonneg (Real.rpow_nonneg (delta_pos _).le _) (wwIncidenceQuantity_nonneg (Nat.cast_nonneg _))
  have H':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hComp hc) hNon
  calc
    _=c*((C^4*K*B)^(-L)*K*J^(-r*L))*((delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card):=by ring
    _ ≤ _:=H'.trans ((by ring_nf : c*(C'^4*K'*B')^(-L)*((delta i)^e*wwIncidenceQuantity (delta i) t Γ' M D.P.card)=
      c*(delta i)^e*(C'^4*K'*B')^(-L)*wwIncidenceQuantity (delta i) t Γ' M D.P.card).le.trans HH)

end
end R532.OS29
