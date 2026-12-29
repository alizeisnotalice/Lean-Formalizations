module
public import R532.ActualWWDiscreteSparse
public import R532.ActualWWGridInductionInterface

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem ww_actual_point_total {n:ℕ}{t K:ℝ}(P:Finset GridPoint)
    (hBox:∀p∈P,inBox n p)(hKT:wwPointKT (delta n) t K P):
    (P.card:ℝ) ≤ K*(delta n)^(-t):=by
  have H:=hKT (0,0) 1 (delta_le_one n)
  have he:P.filter (fun p=>gridDist (delta n) (0,0) p ≤ 1)=P:=by
    apply Finset.filter_true_of_mem
    intro p hp
    have HB:=box_coordinates (hBox p hp)
    have hx:gridX (delta n) (0,0)=0:=by simp[gridX]
    have hy:gridY (delta n) (0,0)=0:=by simp[gridY]
    unfold gridDist
    rw[hx,hy,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonneg HB.1,abs_of_nonneg HB.2.2.1]
    exact max_le HB.2.1.le HB.2.2.2.le
  rw[he,Real.div_rpow (by norm_num:(0:ℝ)≤1) (delta_pos n).le,Real.one_rpow,one_div,←Real.rpow_neg (delta_pos n).le] at H
  exact H

theorem ww_actual_gamma_total {n M:ℕ}{s A C β Γ:ℝ}(D:NiceConfig n s A C M)(hM:0 < M)
    (hRow:∀p∈D.P,wwRowKT (delta n) β Γ (D.rows p)):
    (M:ℝ)*(delta n)^β ≤ Γ:=by
  obtain ⟨p,hp⟩:=D.P_pos
  have H:=hRow p hp 0 1 (delta_le_one n)
  have he:(D.rows p).filter (fun T=>|gridX (delta n) T-0| ≤ 1)=D.rows p:=Finset.filter_true_of_mem
    (fun T hT=>by simpa only [sub_zero] using (D.row_inc p hp T hT).2)
  rw[he,D.row_card p hp,Real.div_rpow (by norm_num:(0:ℝ)≤1) (delta_pos n).le,Real.one_rpow] at H
  exact (by simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
    (le_div_iff₀ (Real.rpow_pos_of_pos (delta_pos _) _)).mp (by simpa only [mul_one_div] using H))

theorem ww_actual_base_quantity {n M:ℕ}{s A C t K Γ:ℝ}(D:NiceConfig n s A C M)(hM:0 < M)
    (ht:0 ≤ t)(ht2:t ≤ 2)(hΓ:0 < Γ)
    (hKT:wwPointKT (delta n) t K D.P)
    (hRow:∀p∈D.P,wwRowKT (delta n) (min t (2-t)) Γ (D.rows p)):
    wwIncidenceQuantity (delta n) t Γ M D.P.card  ≤  K*(delta n)^(-1:ℝ)*(D.U.card:ℝ):=by
  let d:=delta n
  let β:=min t (2-t)
  have hd:=delta_pos n
  have hd1:=delta_le_one n
  have hM0:0 < (M:ℝ):=by exact_mod_cast hM
  have hMP: (M:ℝ) ≤ D.U.card:=by
    obtain ⟨p,hp⟩:=D.P_pos
    exact_mod_cast (D.row_card p hp).symm.le.trans (Finset.card_le_card (D.row_sub p hp))
  have hP:=ww_actual_point_total D.P D.P_box hKT
  have hG:=ww_actual_gamma_total D hM hRow
  have hG':(M:ℝ)*d^β ≤ Γ:=hG
  have hβ:0 ≤ β:=le_min ht (by linarith)
  have hβt:β ≤ t:=min_le_left _ _
  have hβt2:t+β ≤ 2:=by have H:=min_le_right t (2-t);dsimp[β];linarith
  have hRoot:Real.sqrt ((M:ℝ)^3*d^t/Γ) ≤ (M:ℝ)*d^((t-β)/2):=by
    have H₁:(M:ℝ)^3*d^t/Γ ≤ (M:ℝ)^2*d^(t-β):=by
      rw[Real.rpow_sub hd]
      have H₂:(M:ℝ)/Γ ≤ 1/d^β:=(div_le_div_iff₀ hΓ (Real.rpow_pos_of_pos hd _)).mpr (by simpa using hG')
      convert mul_le_mul_of_nonneg_left H₂ (show 0 ≤ (M:ℝ)^2*d^t by exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hd.le _)) using 1 <;> ring
    have HH:=Real.sqrt_le_sqrt H₁
    rw[Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hM0.le] at HH
    conv_rhs at HH => rw[Real.sqrt_eq_rpow (d^(t-β)),←Real.rpow_mul hd.le,show (t-β)*(1/2:ℝ)=(t-β)/2 by ring]
    exact HH
  have hK0:0 ≤ K:=by
    have hp:0 < (D.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr D.P_pos
    exact nonneg_of_mul_nonneg_left (hp.le.trans hP) (Real.rpow_pos_of_pos hd _)
  calc
    _ ≤ ((M:ℝ)*d^((t-β)/2))*(K*d^(-t)):=mul_le_mul hRoot hP (Nat.cast_nonneg _) (mul_nonneg hM0.le (Real.rpow_nonneg hd.le _))
    _=K*(M:ℝ)*d^(-(t+β)/2):=by rw[show (M:ℝ)*d^((t-β)/2)*(K*d^(-t))=K*M*(d^((t-β)/2)*d^(-t)) by ring,←Real.rpow_add hd];congr 1;dsimp[d];ring
    _ ≤ K*(M:ℝ)*d^(-1:ℝ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (mul_nonneg hK0 hM0.le)
    _ ≤ _:=by rw[mul_comm _ (d^(-1:ℝ)),←mul_assoc,mul_comm (d^(-1:ℝ)) K];exact mul_le_mul_of_nonneg_left hMP (mul_nonneg hK0 (Real.rpow_nonneg hd.le _))

/-- Exact discrete two-ended sparse branch. Unlike a uniform
small-s Furstenberg assertion, the genuine coarse separation is
used in the finite pair estimate. -/
theorem ww_actual_sparse_scalar {d ρ C K t Γ M P U:ℝ}
    (hd:0 < d)(hρ:0 < ρ)(hρ1:ρ ≤ 1)(hC:1 ≤ C)(hK:1 ≤ K)(ht:0 ≤ t)(ht2:t ≤ 2)
    (hΓ:1 ≤ Γ)(hM:0 < M)(hP:0 ≤ P)(hU:0 ≤ U)
    (hPT:P ≤ K*d^(-t))
    (hPair:M^2*P/2 ≤ K*(6*C/ρ)^t*U^2):
    wwIncidenceQuantity d t Γ M P ≤ 12*C*K/ρ*Real.sqrt M*U:=by
  have hKt:0 < K:=zero_lt_one.trans_le hK
  have hΓt:0 < Γ:=zero_lt_one.trans_le hΓ
  have hPower:0 < d^t:=Real.rpow_pos_of_pos hd _
  have hA:1 ≤ 6*C/ρ:=(le_div_iff₀ hρ).mpr (by linarith)
  have hPow:(6*C/ρ)^t ≤ (6*C/ρ)^2:=by
    exact (Real.rpow_le_rpow_of_exponent_le hA ht2).trans_eq (Real.rpow_two _)
  have hPP:P*d^t ≤ K:=by
    have HH:=mul_le_mul_of_nonneg_right hPT hPower.le
    rw[mul_assoc,←Real.rpow_add hd,neg_add_cancel,Real.rpow_zero,mul_one] at HH
    exact HH
  have hSq:(wwIncidenceQuantity d t Γ M P)^2=M^3*d^t/Γ*P^2:=by
    unfold wwIncidenceQuantity
    rw[mul_pow,Real.sq_sqrt (by exact div_nonneg (mul_nonneg (pow_nonneg hM.le _) (Real.rpow_nonneg hd.le _)) hΓt.le)]
  have hRightSq:(12*C*K/ρ*Real.sqrt M*U)^2=(12*C*K/ρ)^2*M*U^2:=by
    rw[mul_pow,mul_pow,Real.sq_sqrt hM.le]
  apply (le_of_sq_le_sq _ (by positivity))
  rw[hSq,hRightSq]
  have hInv:1/Γ ≤ 1:=(div_le_one hΓt).mpr hΓ
  have hP2:M^3*d^t/Γ*P^2 ≤ (K*M)*(M^2*P):=by
    calc
      _=(M*d^t*P)*(M^2*P)*(1/Γ):=by ring
      _ ≤ (M*d^t*P)*(M^2*P)*1:=mul_le_mul_of_nonneg_left hInv (by positivity)
      _=(M*(P*d^t))*(M^2*P):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP hM.le) (by positivity) |>.trans_eq (by ring)
  calc
    _ ≤ (K*M)*(M^2*P):=hP2
    _ ≤ (K*M)*(2*K*(6*C/ρ)^t*U^2):=mul_le_mul_of_nonneg_left (by linarith only [hPair]) (by positivity)
    _ ≤ (K*M)*(2*K*(6*C/ρ)^2*U^2):=by gcongr
    _ ≤ _:=by
      have hh:0 ≤ (C/ρ)^2*K^2*M*U^2:=by positivity
      rw[show (K*M)*(2*K*(6*C/ρ)^2*U^2)=72*((C/ρ)^2*K^2*M*U^2) by ring,
        show (12*C*K/ρ)^2*M*U^2=144*((C/ρ)^2*K^2*M*U^2) by ring]
      linarith

end
end R532.OS29
