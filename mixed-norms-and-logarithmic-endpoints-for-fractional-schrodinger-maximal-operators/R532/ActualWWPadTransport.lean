module
public import R532.ActualWWTerminalCases

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem ww_actual_quantity_scale {d a t Γ M P:ℝ}(hd:0 < d)(ha:0 < a)(hΓ:0 < Γ)(hM:0 ≤ M):
    wwIncidenceQuantity (d*a) t Γ M P = a^(t/2)*wwIncidenceQuantity d t Γ M P:=by
  unfold wwIncidenceQuantity
  rw[Real.mul_rpow hd.le ha.le]
  have he:M^3*(d^t*a^t)/Γ=a^t*(M^3*d^t/Γ):=by ring
  rw[he,Real.sqrt_mul (Real.rpow_nonneg ha.le _),Real.sqrt_eq_rpow (a^t),←Real.rpow_mul ha.le]
  rw[show t*(1/2:ℝ)=t/2 by ring]
  ring

/-- Exact index padding, preserving the physical points and labels.
The only price is the displayed fixed reserve, taken on the
terminal scale by the actual local induction. -/
theorem ww_actual_pad_transport {n a M:ℕ}{t C K B Γ e L c J U P:ℝ}
    (ht:0 ≤ t)(ht2:t ≤ 2)(hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hΓ:1 ≤ Γ)(hL:0 ≤ L)(hc:0 ≤ c)
    (hJ:1 ≤ J)(hP:0 ≤ P)
    (hReserve:4^L*(delta a)^(-(4*L+e+t/2)) ≤ J)
    (h: J*(c*((C*(2:ℝ)^a)^4*(4*K)*B)^(-L))*(delta (n+a))^e*
      wwIncidenceQuantity (delta (n+a)) t Γ M P ≤ U):
    c*(C^4*K*B)^(-L)*(delta n)^e*wwIncidenceQuantity (delta n) t Γ M P ≤ U:=by
  have hd:=delta_pos n
  have ha:=delta_pos a
  have hP0:0 < C^4*K*B:=by positivity
  have hX:0 < (2:ℝ)^a:=by positivity
  have h4:0 ≤ (4:ℝ)^L:=Real.rpow_nonneg (by norm_num) _
  have hCoef:((C*(2:ℝ)^a)^4*(4*K)*B)^(-L)=
      (C^4*K*B)^(-L)*(4:ℝ)^(-L)*(delta a)^(4*L):=by
    rw[show (C*(2:ℝ)^a)^4*(4*K)*B=(C^4*K*B)*4*((2:ℝ)^a)^4 by ring,
      Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hP0.le (by norm_num),←Real.rpow_natCast ((2:ℝ)^a) 4,
      ←Real.rpow_mul hX.le,show ((4:ℕ):ℝ)*(-L)= -(4*L) by norm_num <;> ring,
      Real.rpow_neg hX.le]
    have he:((2:ℝ)^a)⁻¹=delta a:=by
      rw[←one_div]
      exact (div_eq_iff hX.ne').2 (by simpa only [mul_comm] using (delta_mul_pow a).symm)
    rw[←Real.inv_rpow hX.le,he]
  have hF:1 ≤ J*(4:ℝ)^(-L)*(delta a)^(4*L+e+t/2):=by
    have h0:0 < (4:ℝ)^(-L)*(delta a)^(4*L+e+t/2):=by positivity
    have HH:=mul_le_mul_of_nonneg_right hReserve h0.le
    have he:(4:ℝ)^L*(delta a)^(-(4*L+e+t/2))*((4:ℝ)^(-L)*(delta a)^(4*L+e+t/2))=1:=by
      rw[show (4:ℝ)^L*(delta a)^(-(4*L+e+t/2))*((4:ℝ)^(-L)*(delta a)^(4*L+e+t/2))=
        ((4:ℝ)^L*(4:ℝ)^(-L))*((delta a)^(-(4*L+e+t/2))*(delta a)^(4*L+e+t/2)) by ring,
        ←Real.rpow_add (by norm_num:0 < (4:ℝ)),←Real.rpow_add ha,add_neg_cancel,neg_add_cancel,Real.rpow_zero,Real.rpow_zero,mul_one]
    rw[he] at HH
    exact HH.trans_eq (by ring)
  have hQ:0 ≤ wwIncidenceQuantity (delta n) t Γ M P:=wwIncidenceQuantity_nonneg hP
  apply h.trans'
  rw[hCoef,delta_add,Real.mul_rpow hd.le ha.le,ww_actual_quantity_scale hd ha (zero_lt_one.trans_le hΓ) (Nat.cast_nonneg _)]
  have hEq:(delta a)^(4*L+e+t/2)=(delta a)^(4*L)*(delta a)^e*(delta a)^(t/2):=by rw[Real.rpow_add ha,Real.rpow_add ha]
  rw[hEq] at hF
  calc
    _ ≤ (c*(C^4*K*B)^(-L)*(delta n)^e*wwIncidenceQuantity (delta n) t Γ M P)*(J*(4:ℝ)^(-L)*((delta a)^(4*L)*(delta a)^e*(delta a)^(t/2))):=
      le_mul_of_one_le_right (by positivity [delta_pos n]) (hF.trans_eq (by ring))
    _=_:=by ring

end
end R532.OS29
