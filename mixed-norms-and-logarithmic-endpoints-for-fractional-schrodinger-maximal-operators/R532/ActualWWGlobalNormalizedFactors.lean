module
public import R532.ActualWWGlobalNormalizedLoss

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5500000

theorem wwGlobal_C_factor_bound (n w:ℕ){C η J:ℝ}
    (hC:0 ≤ C)(hη:0 ≤ η)(hJ:1440 ≤ J)
    (hLarge:2*((C+2)*(2:ℝ)^w+4)+1 ≤ J)(hCbase:2*(C+4)+1 ≤ J)
    (hW:(delta w)^(-η) ≤ J):
    wwGlobalCComposeFactor C (448*(2*((C+2)*(2:ℝ)^w+4)+1)*(4*(delta (n+w))^(-η)))+1
      ≤ J^(8:ℝ)*(delta n)^(-η):=by
  let α:=delta n
  let X:=α^(-η)
  let A:=448*(2*((C+2)*(2:ℝ)^w+4)+1)*(4*(delta (n+w))^(-η))
  have hJ0:0<J:=by linarith
  have hJ1:1 ≤ J:=by linarith
  have hX:1 ≤ X:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (neg_nonpos.mpr hη)
  have hA:0 ≤ A:=by unfold A;positivity [delta_pos (n+w)]
  have hAs:A ≤ J^4*X:=by
    unfold A
    rw [delta_add,Real.mul_rpow (delta_pos n).le (delta_pos w).le]
    change 448*(2*((C+2)*(2:ℝ)^w+4)+1)*(4*(X*(delta w)^(-η))) ≤ J^4*X
    have H1:(448:ℝ)*(2*((C+2)*(2:ℝ)^w+4)+1) ≤ J*J:=mul_le_mul (by linarith) hLarge (by positivity) hJ0.le
    have H2:4*(X*(delta w)^(-η)) ≤ J*(X*J):=mul_le_mul (by linarith)
      (mul_le_mul_of_nonneg_left hW (by linarith)) (mul_nonneg (by linarith) (Real.rpow_nonneg (delta_pos w).le _)) hJ0.le
    exact (mul_le_mul H1 H2 (by positivity [show 0 ≤ X by linarith,delta_pos w]) (by positivity)).trans_eq (by ring)
  have hJ4:1 ≤ J^4:=one_le_pow₀ hJ1
  have hBase:1 ≤ J^4*X:=(by simpa only [one_mul] using mul_le_mul hJ4 hX (by norm_num:0 ≤ (1:ℝ)) (by positivity))
  have h4:4+5*A ≤ J^5*X:=by
    calc
      _ ≤ 9*(J^4*X):=by linarith [hAs,hBase]
      _ ≤ J*(J^4*X):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=_:=by ring
  have hJ6:1 ≤ J^6*X:=(by simpa only [one_mul] using mul_le_mul (one_le_pow₀ hJ1 : 1 ≤ J^6) hX (by norm_num:0 ≤ (1:ℝ)) (by positivity))
  change (4+5*A)*(2*(C+4)+1)*2+1 ≤ J^(8:ℝ)*X
  calc
    _ ≤ (J^5*X*J)*2+1:=by gcongr
    _=2*(J^6*X)+1:=by ring
    _ ≤ 3*(J^6*X):=by linarith
    _ ≤ J*(J^6*X):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = J^7*X:=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)) (by linarith)

theorem wwGlobal_C_mass_loss_bound {J Jmass:ℝ}{N U:ℕ}(hJ:1≤J)(hm:0 ≤ Jmass)
    (hM:Jmass ≤ J^10)(hN:(N:ℝ) ≤ J)(hU:(Nat.log 2 U:ℝ)+1 ≤ J):
    Jmass*N*((Nat.log 2 U:ℝ)+1) ≤ J^(12:ℝ):=by
  have h0:0 ≤ J:=by linarith
  have H:=mul_le_mul (mul_le_mul hM hN (Nat.cast_nonneg _) (by positivity)) hU (by positivity) (by positivity)
  exact H.trans_eq (by norm_num [Real.rpow_natCast];ring)

end
end R532.OS29
