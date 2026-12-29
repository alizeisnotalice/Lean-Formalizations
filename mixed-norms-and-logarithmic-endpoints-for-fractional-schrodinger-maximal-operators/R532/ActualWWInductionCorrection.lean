module
public import R532.ActualWWInternalInduction
public import R532.ActualWWTerminalTransport
public import R532.ActualWWGridPadding

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The true tolerance correction removes large incidence
tolerances at the same level, and costs no induction coefficient.
The retained point set is exactly the original one. -/
theorem ww_actual_internal_correction {n:ℕ}{t η β e L c:ℝ}
    (hc:0≤c)(hL:3≤L)
    (hBound:∀ C K B Γ ρ:ℝ,1≤C → C≤8 → 1≤K → 1≤B → 1≤Γ →
      delta n≤ρ → ρ≤(delta n)^η →
      ∀ M:ℕ,0<M→∀D:NiceConfig n 0 1 C M,
      wwPointKT (delta n) t K D.P →
      (∀p∈D.P,wwRowKT (delta n) (min t (2-t)) Γ (D.rows p)) →
      (∀p∈D.P,wwRowCoarse ρ (delta n) β B (D.rows p)) →
      c*(delta n)^e*(C^4*K*B)^(-L)*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ D.U.card):
    WWGridInternalAt n t η β e L c:=by
  intro C K B Γ ρ hC hK hB hΓ hρ hρ' M hM D hKT hR hRow
  by_cases h:C≤8
  · exact hBound C K B Γ ρ hC h hK hB hΓ hρ hρ' M hM D hKT hR hRow
  have hC8:8<C:=lt_of_not_ge h
  obtain ⟨m,hm,E,hEP,hMass,hU,hEΓ,hEB⟩:=ww_corrected_grid hC hM D hR hRow
  have he:1≤B*(2*C+1):=one_le_mul_of_one_le_of_one_le hB (by linarith)
  have hRec:=hBound 1 K (B*(2*C+1)) Γ ρ le_rfl (by norm_num) hK he hΓ hρ hρ' m hm E
    (hEP.symm ▸ hKT) hEΓ hEB
  have hPpos:0<(D.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr D.P_pos
  have hs:0≤wwIncidenceQuantity (delta n) t Γ m E.P.card:=wwIncidenceQuantity_nonneg (Nat.cast_nonneg _)
  have hQ:wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ (2*C+1)^2*wwIncidenceQuantity (delta n) t Γ m E.P.card:=by
    rw[hEP]
    unfold wwIncidenceQuantity
    have hm0:0≤(m:ℝ):=Nat.cast_nonneg _
    have hΓp:0<Γ:=zero_lt_one.trans_le hΓ
    have hD0:0≤(delta n)^t:=Real.rpow_nonneg (delta_pos _).le _
    have hX:0≤(2*C+1):=by positivity
    have hSq:(M:ℝ)^3*(delta n)^t/Γ ≤ (2*C+1)^4*((m:ℝ)^3*(delta n)^t/Γ):=by
      rw[←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hΓp.le
      have H:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) M) hMass 3
      rw[mul_pow] at H
      have H':(2*C+1)^3≤(2*C+1)^4:=by
        rw[pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      calc
        _ ≤ ((2*C+1)^3*(m:ℝ)^3)*(delta n)^t:=mul_le_mul_of_nonneg_right H hD0
        _ ≤ _:=by exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H' (pow_nonneg hm0 3)) hD0).trans_eq (by ring)
    have H:=Real.sqrt_le_sqrt hSq
    rw[show (2*C+1)^4=((2*C+1)^2)^2 by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)] at H
    exact (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)).trans_eq (by ring)
  have hCratio:1≤C^4/(2*C+1):=(le_div_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg C,sq_nonneg (C^2),mul_nonneg (show 0≤C-8 by linarith) (show 0≤C^3 by positivity)])
  have hPow:(2*C+1)^2*(2*C+5)≤(C^4/(2*C+1))^L:=by
    have hC2:C^2≤C^4/(2*C+1):=(le_div_iff₀ (by positivity)).2 (by
      have hx:2*C+1≤C^2:=by nlinarith
      exact (mul_le_mul_of_nonneg_left hx (sq_nonneg C)).trans_eq (by ring))
    have hProd:(2*C+1)^2*(2*C+5)≤C^6:=by
      have hC3:2*C+1≤C^2:=by nlinarith
      have hC5:2*C+5≤C^2:=by nlinarith
      calc
        _≤(C^2)^2*C^2:=mul_le_mul (pow_le_pow_left₀ (by positivity) hC3 2) hC5 (by positivity) (by positivity)
        _=_:=by ring
    exact hProd.trans ((by
      rw[show C^6=(C^2)^3 by ring,←Real.rpow_natCast (C^2) 3]
      exact Real.rpow_le_rpow (sq_nonneg _) hC2 (by norm_num) : C^6≤(C^4/(2*C+1))^(3:ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le hCratio hL))
  have hCoeff:(C^4*K*B)^(-L)*((2*C+1)^2*(2*C+5)) ≤ (1^4*K*(B*(2*C+1)))^(-L):=by
    refine (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
    rw[Real.rpow_neg (show 0≤C^4*K*B by positivity),←div_eq_inv_mul,←Real.div_rpow (by positivity) (by positivity)]
    rw[show (C^4/(2*C+1))/(C^4*K*B)=1/(1^4*K*(B*(2*C+1))) by field_simp <;> ring]
    rw[Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,one_div,←Real.rpow_neg (by positivity)]
  apply (le_of_mul_le_mul_right ?_ (show 0<2*C+5 by positivity))
  calc
    _ ≤ (c*(delta n)^e*(C^4*K*B)^(-L)*((2*C+1)^2*wwIncidenceQuantity (delta n) t Γ m E.P.card))*(2*C+5):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity [delta_pos n])) (by positivity)
    _ ≤ (c*(delta n)^e*(1^4*K*(B*(2*C+1)))^(-L))*wwIncidenceQuantity (delta n) t Γ m E.P.card:=by
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoeff (by positivity [delta_pos n] : 0≤c*(delta n)^e)) hs using 1 <;> ring
    _ ≤ _:=hRec.trans (hU.trans_eq (mul_comm _ _))

end
end R532.OS29
