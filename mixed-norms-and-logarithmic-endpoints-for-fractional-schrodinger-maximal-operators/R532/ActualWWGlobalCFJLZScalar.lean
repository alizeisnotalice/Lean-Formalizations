module
public import R532.ActualWWGlobalCFJLZPhysicalGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532.OS29
open Set Finset Filter Asymptotics
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

def wwCFJLZIncConstant (t e V c:ℝ):ℝ:=
  c*(wwCFJLZScale V/16)^(e+t/2)*(3*(⌈2*V⌉₊+1:ℝ))^(-1/2:ℝ)/(90*8*10^9*140*35)

theorem wwCFJLZIncConstant_pos {t e V c:ℝ}(hV:0 ≤ V)(hc:0<c):0<wwCFJLZIncConstant t e V c:=by
  unfold wwCFJLZIncConstant
  positivity [wwCFJLZScale_pos hV]

theorem wwCFJLZ_scalar_finish {δ η t γ u B F V e c C M T A h loss:ℝ}
    (hδ:0<δ)(hδ1:δ ≤ 1)(hη:0<η)(hη1:η<1/4)(ht:0<t)(ht2:t<2)
    (hγ:0 ≤ γ)(hγsmall:γ ≤ η/4)(he:0 ≤ e)(hesmall:e ≤ η/4)
    (hu:0<u)(hB:0<B)(hF:1 ≤ F)(hV:0 ≤ V)(hc:0<c)(hC:0<C)
    (hM:0 ≤ M)(hT:0 ≤ T)(hA:0 ≤ A)(hh:0<h)(hδh:wwCFJLZScale V*δ/16 ≤ h)
    (hMass:M/(90*C*δ^t) ≤ T)
    (hloss:loss ≤ δ^(-η/4))
    (hGain:c*h^e*wwGlobalQuantity h t (3*(⌈2*V⌉₊+1:ℝ)*B) u T ≤
      ((8*10^9:ℝ)*loss*140*δ^(-η*(t+3*γ)/2))*(35*F*A)):
    wwCFJLZIncConstant t e V c*δ^(2*η-t/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*M/C ≤ F*A:=by
  let k:=wwCFJLZScale V/16
  let Z:=3*(⌈2*V⌉₊+1:ℝ)
  let E:=η*(t+3*γ)/2+η/4
  let D:ℝ:=8*10^9*140*35
  have hk:0<k:=by unfold k;positivity [wwCFJLZScale_pos hV]
  have hZ:0<Z:=by unfold Z;positivity
  have hD:0<D:=by unfold D;norm_num
  have hExp:e+E ≤ 2*η:=by
    unfold E
    have h1:η*(t+3*γ) ≤ η*(2+3*(η/4)):=mul_le_mul_of_nonneg_left (by linarith) hη.le
    have h2:=mul_le_mul_of_nonneg_left hη1.le hη.le
    nlinarith [hesmall,h1,h2]
  have hQuantity:wwGlobalQuantity h t (Z*B) u T=u^(3/2:ℝ)*h^(t/2)*Z^(-1/2:ℝ)*B^(-1/2:ℝ)*T:=by
    unfold wwGlobalQuantity
    rw [Real.sqrt_eq_rpow,Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
      ←Real.rpow_natCast_mul hu.le,←Real.rpow_mul hh.le,Real.mul_rpow hZ.le hB.le,show (-1/2:ℝ)=-(1/2:ℝ) by ring,Real.rpow_neg hZ.le,Real.rpow_neg hB.le]
    norm_num
    rw [div_eq_mul_inv,mul_inv]
    ring <;> simp
  have hLowPow:(k*δ)^(e+t/2) ≤ h^(e+t/2):=Real.rpow_le_rpow (by positivity) (by convert hδh using 1 <;> ring) (by linarith)
  have hL: (c*k^(e+t/2)*δ^(e+t/2)*u^(3/2:ℝ)*Z^(-1/2:ℝ)*B^(-1/2:ℝ))*(M/(90*C*δ^t)) ≤
      c*h^e*wwGlobalQuantity h t (Z*B) u T:=by
    rw [hQuantity]
    have hE':(k*δ)^(e+t/2)=k^(e+t/2)*δ^(e+t/2):=Real.mul_rpow hk.le hδ.le
    rw [hE'] at hLowPow
    have hPow:=mul_le_mul_of_nonneg_right hLowPow (show 0 ≤ c*u^(3/2:ℝ)*Z^(-1/2:ℝ)*B^(-1/2:ℝ) by positivity)
    have hP:(c*k^(e+t/2)*δ^(e+t/2)*u^(3/2:ℝ)*Z^(-1/2:ℝ)*B^(-1/2:ℝ)) ≤
      c*h^(e+t/2)*u^(3/2:ℝ)*Z^(-1/2:ℝ)*B^(-1/2:ℝ):=by convert hPow using 1 <;> ring
    calc
      _ ≤ (c*h^(e+t/2)*u^(3/2:ℝ)*Z^(-1/2:ℝ)*B^(-1/2:ℝ))*T:=
        mul_le_mul hP hMass (by positivity) (by positivity)
      _=_:=by rw [Real.rpow_add hh];ring
  have hUpper: c*h^e*wwGlobalQuantity h t (Z*B) u T ≤ D*δ^(-E)*(F*A):=by
    apply hGain.trans
    calc
      _ ≤ ((8*10^9:ℝ)*δ^(-η/4)*140*δ^(-η*(t+3*γ)/2))*(35*F*A):=by
        gcongr <;> positivity
      _= _:=by
        unfold D E
        rw [show - (η*(t+3*γ)/2+η/4)=(-η/4)+(-η*(t+3*γ)/2) by ring,Real.rpow_add hδ]
        ring
  have hK: (c*k^(e+t/2)*δ^(e-t/2)*u^(3/2:ℝ)*Z^(-1/2:ℝ)*B^(-1/2:ℝ))*M/(90*C) ≤ D*δ^(-E)*(F*A):=by
    apply (le_trans ?_ (hL.trans hUpper))
    rw [show e-t/2=(e+t/2)-t by ring,Real.rpow_sub hδ]
    ring_nf
    rfl
  have hPos:0<D*δ^(-E):=mul_pos hD (Real.rpow_pos_of_pos hδ _)
  have hFin:= (div_le_iff₀ hPos).mpr (hK.trans_eq (mul_comm _ _))
  have hFin':wwCFJLZIncConstant t e V c*δ^(e+E-t/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*M/C ≤ F*A:=by
    apply hFin.trans' 
    unfold wwCFJLZIncConstant k Z D
    rw [show e+E-t/2=(e-t/2)+E by ring,Real.rpow_add hδ,Real.rpow_neg hδ.le]
    field_simp [hC.ne',(Real.rpow_pos_of_pos hδ E).ne']
    ring <;> simp
  have hPow:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show e+E-t/2 ≤ 2*η-t/2 by linarith)
  apply hFin'.trans'
  have HH:=mul_le_mul_of_nonneg_left hPow (show 0 ≤ wwCFJLZIncConstant t e V c*B^(-1/2:ℝ)*u^(3/2:ℝ)*M/C by positivity [wwCFJLZIncConstant_pos (t:=t) (e:=e) hV hc])
  convert HH using 1 <;> ring

end
end R532.OS29
