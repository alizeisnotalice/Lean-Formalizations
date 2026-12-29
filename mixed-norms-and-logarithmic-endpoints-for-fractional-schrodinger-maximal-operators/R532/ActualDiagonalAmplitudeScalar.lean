module
public import R532.ActualDiagonalPhysicalCellTwoPower
@[expose] public section
namespace R532
open Set Filter Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalAmplitude_scalar {r ε A b x:ℝ}(hr:0<r)(hε:0<ε)(hε1:ε<1)
    (hA:0<A)(hb:0<b)(hx:0≤x)
    (hM₁:b^r*x^(r*(1-ε))≤A^r)(hM₂:b^r*x^(r*(1+ε))≤A^r):
    b*x≤A*(b/A)^(ε/(1+ε))∧b*x≤A*(A/b)^(ε/(1-ε)):=by
  have scalar {s:ℝ}(hs:0<s)(H:b^r*x^(r*s)≤A^r):b*x≤A*(b/A)^(1-1/s):=by
    have HH:(b*x^s)^r≤A^r:=by rw[Real.mul_rpow hb.le (Real.rpow_nonneg hx _),←Real.rpow_mul hx,mul_comm s r];exact H
    have H1:b*x^s≤A:=(Real.rpow_le_rpow_iff (by positivity) hA.le hr).mp HH
    have H2:x^s≤A/b:=(le_div_iff₀ hb).mpr (by simpa only[mul_comm] using H1)
    have HX:x≤(A/b)^(s⁻¹):=by
      have H3:=Real.rpow_le_rpow (Real.rpow_nonneg hx _) H2 (inv_nonneg.mpr hs.le)
      rw[←Real.rpow_mul hx,mul_inv_cancel₀ hs.ne',Real.rpow_one] at H3
      exact H3
    refine (mul_le_mul_of_nonneg_left HX hb.le).trans_eq ?_
    rw[Real.div_rpow hA.le hb.le,Real.div_rpow hb.le hA.le]
    have hEq:b^s⁻¹*b^(1-1/s)=b:=by rw[←Real.rpow_add hb,show s⁻¹+(1-1/s)=1 by ring,Real.rpow_one]
    have hEq':A^s⁻¹*A^(1-1/s)=A:=by rw[←Real.rpow_add hA,show s⁻¹+(1-1/s)=1 by ring,Real.rpow_one]
    rw[←mul_div_assoc,←mul_div_assoc]
    apply (div_eq_div_iff (Real.rpow_pos_of_pos hb _).ne' (Real.rpow_pos_of_pos hA _).ne').mpr
    calc
      _=b*(A^s⁻¹*A^(1-1/s)):=by ring
      _=b*A:=by rw[hEq']
      _=A*(b^s⁻¹*b^(1-1/s)):=by rw[hEq];ring
      _=_:=by ring
  have H2:=scalar (by positivity:0<1+ε) hM₂
  have H1:=scalar (sub_pos.mpr hε1) hM₁
  refine ⟨?_,?_⟩
  · exact H2.trans_eq (by congr 2;field_simp;ring)
  · refine H1.trans_eq ?_
    rw[show 1-1/(1-ε)= -(ε/(1-ε)) by field_simp;ring,Real.rpow_neg (div_nonneg hb.le hA.le),←Real.inv_rpow (div_nonneg hb.le hA.le),inv_div]
end
end R532
