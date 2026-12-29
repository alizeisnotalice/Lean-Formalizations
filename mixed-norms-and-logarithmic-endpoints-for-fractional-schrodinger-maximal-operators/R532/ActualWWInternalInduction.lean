module
public import R532.ActualWWToleranceCorrection
public import R532.ActualWWBaseSparseScalar

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Stronger penalty bookkeeping used internally. The separate
tolerance exponent permits true correction to a fixed incidence
tolerance without an unaccounted factor in the recursive theorem. -/
def WWGridInternalAt (n:ℕ)(t η β₀ e L c:ℝ):Prop:=
  ∀ C K B Γ ρ:ℝ,1 ≤ C → 1 ≤ K → 1 ≤ B → 1 ≤ Γ → 
    delta n ≤ ρ → ρ ≤ (delta n)^η → 
    ∀ M:ℕ,0 < M → ∀D:NiceConfig n 0 1 C M,
    wwPointKT (delta n) t K D.P → 
    (∀p∈D.P,wwRowKT (delta n) (min t (2-t)) Γ (D.rows p)) → 
    (∀p∈D.P,wwRowCoarse ρ (delta n) β₀ B (D.rows p)) → 
    c*(delta n)^e*(C^4*K*B)^(-L)*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ (D.U.card:ℝ)

theorem ww_actual_internal_export {n:ℕ}{t η β₀ e L c:ℝ}
    (hL:0 ≤ L)(hc:0 ≤ c)(h:WWGridInternalAt n t η β₀ e L c):
    WWGridIncidenceAt n t η β₀ e (4*L) c:=by
  intro C K B Γ ρ hC hK hB hΓ hρ hρη M hM D hKT hRow hCoarse
  have hp:0 < C*K*B:=by positivity
  have hq:0 < C^4*K*B:=by positivity
  have hPower:C^4*K*B  ≤  (C*K*B)^4:=by
    have hK':K ≤ K^4:=by
      have H:=Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1:ℝ) ≤ 4)
      simpa only [Real.rpow_one,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using H
    have hB':B ≤ B^4:=by
      have H:=Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (1:ℝ) ≤ 4)
      simpa only [Real.rpow_one,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using H
    rw[mul_pow,mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hK' (by positivity)) hB' (zero_le_one.trans hB) (by positivity)
  have he:(C*K*B)^(-(4*L)) ≤ (C^4*K*B)^(-L):=by
    rw[show -(4*L)=(4:ℝ)*(-L) by ring,Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_nonpos hq (by simpa only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using hPower) (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hc (Real.rpow_nonneg (delta_pos _).le _))) (wwIncidenceQuantity_nonneg (Nat.cast_nonneg _))).trans
    (h C K B Γ ρ hC hK hB hΓ hρ hρη M hM D hKT hRow hCoarse)

theorem ww_actual_internal_easy {n M:ℕ}{C K B Γ t e L c γ:ℝ}
    (hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hΓ:1 ≤ Γ)(ht:0 ≤ t)(ht2:t ≤ 2)
    (he:0 ≤ e)(hL:1 ≤ L)(hc:0 ≤ c)(hc1:c ≤ 1)(hM:0 < M)
    (D:NiceConfig n 0 1 C M)(hKT:wwPointKT (delta n) t K D.P)
    (hRow:∀p∈D.P,wwRowKT (delta n) (min t (2-t)) Γ (D.rows p))
    (hEasy:c ≤ delta n ∨ (0 < γ∧1 ≤ γ*(L-1)∧(delta n)^(-γ) ≤ C^4*K*B)):
    c*(delta n)^e*(C^4*K*B)^(-L)*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ D.U.card:=by
  let d:=delta n
  let P:=C^4*K*B
  have hd:=delta_pos n
  have hd1:=delta_le_one n
  have hP:1 ≤ P:=by dsimp[P];exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hK) hB
  have hKp:K ≤ P:=by
    dsimp[P]
    have hC4:1≤C^4:=one_le_pow₀ hC
    have H:K≤C^4*K:=by simpa using mul_le_mul_of_nonneg_right hC4 (zero_le_one.trans hK)
    exact H.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (show 0≤C^4*K by positivity))
  have hQ:=ww_actual_base_quantity D hM ht ht2 (zero_lt_one.trans_le hΓ) hKT hRow
  have hCoef:c*d^e*P^(-L)*(K*d^(-1:ℝ)) ≤ 1:=by
    rcases hEasy with hSmall|⟨hγ,hγL,hLarge⟩
    · have hPow:P^(-L)*K ≤ 1:=by
        calc
          _ ≤ P^(-L)*P:=mul_le_mul_of_nonneg_left hKp (Real.rpow_nonneg (zero_le_one.trans hP) _)
          _=P^(1-L):=by have H:=Real.rpow_add (zero_lt_one.trans_le hP) (-L) 1;rw[Real.rpow_one,show -L+1=1-L by ring] at H;exact H.symm
          _ ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
      have hdE:d^e ≤ 1:=Real.rpow_le_one hd.le hd1 he
      have hdI:c*d^(-1:ℝ) ≤ 1:=by
        rw[Real.rpow_neg hd.le,Real.rpow_one,←div_eq_mul_inv];exact (div_le_one hd).mpr hSmall
      calc
        _= (c*d^(-1:ℝ))*d^e*(P^(-L)*K):=by ring
        _ ≤ 1*1*1:=mul_le_mul (mul_le_mul hdI hdE (Real.rpow_nonneg hd.le _) (by norm_num)) hPow
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hP) _) (zero_le_one.trans hK)) (by norm_num)
        _=_:=by norm_num
    · have hPow:P^(1-L) ≤ d:=by
        have H:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd _) hLarge (by linarith : 1-L ≤ 0)
        rw[←Real.rpow_mul hd.le] at H
        refine H.trans ?_
        rw[←Real.rpow_one d]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by nlinarith only [hγL])
      have hPk:P^(-L)*K ≤ d:=by
        exact (mul_le_mul_of_nonneg_left hKp (Real.rpow_nonneg (zero_le_one.trans hP) _)).trans
          ((by have H:=Real.rpow_add (zero_lt_one.trans_le hP) (-L) 1;rw[Real.rpow_one,show -L+1=1-L by ring] at H;exact H.symm : P^(-L)*P=P^(1-L)).le.trans hPow)
      have hInv:P^(-L)*K*d^(-1:ℝ) ≤ 1:=by
        rw[Real.rpow_neg hd.le,Real.rpow_one,←div_eq_mul_inv];exact (div_le_one hd).mpr hPk
      calc
        _=c*d^e*(P^(-L)*K*d^(-1:ℝ)):=by ring
        _ ≤ 1*1*1:=mul_le_mul (mul_le_mul hc1 (Real.rpow_le_one hd.le hd1 he) (Real.rpow_nonneg hd.le _) (by norm_num)) hInv
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hP) _) (zero_le_one.trans hK)) (Real.rpow_nonneg hd.le _)) (by norm_num)
        _=_:=by norm_num
  calc
    _ ≤ (c*d^e*P^(-L))*(K*d^(-1:ℝ)*(D.U.card:ℝ)):=mul_le_mul_of_nonneg_left hQ (by positivity)
    _ ≤ D.U.card:=by rw[←mul_assoc (c*d^e*P^(-L)) (K*d^(-1:ℝ))]; exact (mul_le_mul_of_nonneg_right hCoef (Nat.cast_nonneg _)).trans_eq (by ring)

end
end R532.OS29
