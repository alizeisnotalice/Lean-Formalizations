module
public import R532.ActualDiagonalGoodNormInterp
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section

theorem diagonal_bad_scale {α p q r N l J M:ℝ}(hp:2≤p)(hp3:p<3)(hq:q=2*p/(p-1))(hpr:p.HolderConjugate r)
    (hN:0<N)(hl:0<l)(hJ:0≤J)(hM:0≤M)(hScale:N^(1-α)*l≤2)
    (u:ActualL2)
    (hMass:eLpNorm' ((N^(-(1/p-1/q+α*(1/2-1/p))))•(u:ℝ→ℂ)) r volume≤ENNReal.ofReal (J*M^(1-1/q))):
    eLpNorm' ((N^(-α/(2*p)))•(u:ℝ→ℂ)) r volume≤
      ENNReal.ofReal (J*2^(1/p-1/q)*l^(1/r)*(M/l)^(1-1/q)):=by
  let e:=1/p-1/q
  let v:=1-1/q
  let s:=α/(2*p)
  let s₁:=1/p-1/q+α*(1/2-1/p)
  have hp0:0<p:=by linarith
  have hr:=hpr.symm.pos
  have hv:0≤v:=by
    dsimp[v]
    have hq0:0<q:=by rw[hq];exact div_pos (mul_pos (by norm_num) hp0) (by linarith)
    have hq1:1≤q:=by rw[hq];exact (le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
    exact sub_nonneg.mpr ((div_le_one hq0).mpr hq1)
  have he:0<e:=by
    unfold e
    rw[hq]
    field_simp
    nlinarith
  have he':s₁-s=(1-α)*e:=by
    unfold s₁ s e
    rw[hq];field_simp;ring
  have hV:v=e+1/r:=by
    have H:=hpr.inv_add_inv_eq_one
    unfold v e
    simp only[one_div] at *
    linarith
  have hEq:(N^(-s))•(u:ℝ→ℂ)=N^(s₁-s)•((N^(-s₁))•(u:ℝ→ℂ)):=by
    rw[smul_smul,←Real.rpow_add hN,show s₁-s+ -s₁= -s by ring]
  rw[show -α/(2*p)= -s by unfold s;ring,hEq,
    eLpNorm'_const_smul (N^(s₁-s):ℝ) hr,←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _)]
  refine (mul_le_mul_right hMass _).trans ?_
  rw[←ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hPow:N^(s₁-s)*l^e≤2^e:=by
    rw[he',Real.rpow_mul hN.le,←Real.mul_rpow (Real.rpow_nonneg hN.le _) hl.le]
    exact Real.rpow_le_rpow (by positivity) hScale he.le
  have hMEq:M^v=l^v*(M/l)^v:=by
    rw[←Real.mul_rpow hl.le (by positivity),show l*(M/l)=M by field_simp]
  change N^(s₁-s)*(J*M^v)≤J*2^e*l^(1/r)*(M/l)^v
  rw[hMEq,show l^v=l^e*l^(1/r) by rw[hV,Real.rpow_add hl]]
  calc
    _=J*(N^(s₁-s)*l^e)*l^(1/r)*(M/l)^v:=by ring
    _≤_:=by gcongr
end
end R532
