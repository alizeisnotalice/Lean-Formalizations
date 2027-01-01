module
public import R587.ActualCornerScalarMeasure
@[expose] public section
noncomputable section
namespace R587
open Polynomial
open Polynomial.Chebyshev

def cornerJacobi (σ:ℝ)(n:ℕ):ℝ:=if n=0 then Real.sqrt (1+σ) else 1

theorem cornerJacobi_pos {σ:ℝ}(hσ:0≤σ)(n:ℕ):0<cornerJacobi σ n:=by
  unfold cornerJacobi;split <;> positivity

theorem cornerScalarPoly_recurrence_zero {σ:ℝ}(hσ:0≤σ):
    2*X*cornerScalarPoly σ 0= C (cornerJacobi σ 0)*cornerScalarPoly σ 1:=by
  have h:Real.sqrt (1+σ)≠0:=by positivity
  rw [cornerScalarPoly,cornerJacobi,if_pos rfl,cornerScalarPoly_one,←mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,one_mul,U_one,mul_one]

theorem cornerScalarPoly_recurrence_one {σ:ℝ}(hσ:0≤σ):
    2*X*cornerScalarPoly σ 1=C (cornerJacobi σ 1)*cornerScalarPoly σ 2+
      C (cornerJacobi σ 0)*cornerScalarPoly σ 0:=by
  let d:=Real.sqrt (1+σ)
  have hd:0<d:=by unfold d;positivity
  have hd2:d*d=1+σ:=by unfold d;exact Real.mul_self_sqrt (by linarith)
  rw [cornerScalarPoly_one,U_one,cornerJacobi,if_neg (by omega:1≠0),cornerJacobi,if_pos rfl,show cornerScalarPoly σ 2=C d⁻¹*(U ℝ 2-C σ*U ℝ 0) from rfl,show cornerScalarPoly σ 0=1 from rfl]
  norm_num [U_add_two,U_zero,U_one]
  have hU2:U ℝ 2=2*X*(2*X)-1:=by
    have H:=U_add_two ℝ 0
    simpa [U_zero,U_one] using H
  rw [hU2]
  change 2*X*(C d⁻¹*(2*X))= C d⁻¹*(2*X*(2*X)-1-C σ)+C d
  have he: C d⁻¹*(1+C σ)=C d:=by
    rw [←map_one (Polynomial.C (R:=ℝ)),←map_add,←map_mul,←hd2,←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
  calc
    _=C d⁻¹*(2*X*(2*X)):=by ring
    _=_:=by rw [←he];ring

theorem cornerScalarPoly_recurrence_high (σ:ℝ)(m:ℕ):
    2*X*cornerScalarPoly σ (m+2)=C (cornerJacobi σ (m+2))*cornerScalarPoly σ (m+3)+
      C (cornerJacobi σ (m+1))*cornerScalarPoly σ (m+1):=by
  have h₀:(m+2:ℕ)≠0:=by omega
  have h₁:(m+1:ℕ)≠0:=by omega
  rw [cornerJacobi,if_neg h₀,cornerJacobi,if_neg h₁,C_1,one_mul,one_mul,
    show cornerScalarPoly σ (m+2)=C ((Real.sqrt (1+σ))⁻¹)*(U ℝ ((m+2:ℕ):ℤ)-C σ*U ℝ (((m+2:ℕ):ℤ)-2)) from rfl,
    show cornerScalarPoly σ (m+3)=C ((Real.sqrt (1+σ))⁻¹)*(U ℝ ((m+3:ℕ):ℤ)-C σ*U ℝ (((m+3:ℕ):ℤ)-2)) from rfl,
    show cornerScalarPoly σ (m+1)=C ((Real.sqrt (1+σ))⁻¹)*(U ℝ ((m+1:ℕ):ℤ)-C σ*U ℝ (((m+1:ℕ):ℤ)-2)) from rfl]
  push_cast
  have hU₀:2*X*U ℝ ((m:ℤ)+2)=U ℝ ((m:ℤ)+3)+U ℝ ((m:ℤ)+1):=by
    have H:=U_add_two ℝ ((m:ℤ)+1)
    rw [show (m:ℤ)+1+2=(m:ℤ)+3 by ring,show (m:ℤ)+1+1=(m:ℤ)+2 by ring] at H
    rw [H];ring
  have hU₁:2*X*U ℝ (m:ℤ)=U ℝ ((m:ℤ)+1)+U ℝ ((m:ℤ)-1):=by
    have H:=U_add_two ℝ ((m:ℤ)-1)
    rw [show (m:ℤ)-1+2=(m:ℤ)+1 by ring,show (m:ℤ)-1+1=(m:ℤ) by ring] at H
    rw [H];ring
  simp only [show (m:ℤ)+1+1=(m:ℤ)+2 by ring,show (m:ℤ)+2+1=(m:ℤ)+3 by ring,
    show (m:ℤ)+2-2=(m:ℤ) by ring,show (m:ℤ)+3-2=(m:ℤ)+1 by ring,show (m:ℤ)+1-2=(m:ℤ)-1 by ring]
  calc
    _=C ((Real.sqrt (1+σ))⁻¹)*(2*X*U ℝ ((m:ℤ)+2)-C σ*(2*X*U ℝ (m:ℤ))):=by ring
    _=_:=by rw [hU₀,hU₁];ring

theorem cornerScalarPoly_recurrence {σ:ℝ}(hσ:0≤σ)(n:ℕ):
    2*X*cornerScalarPoly σ n=C (cornerJacobi σ n)*cornerScalarPoly σ (n+1)+
      if n=0 then 0 else C (cornerJacobi σ (n-1))*cornerScalarPoly σ (n-1):=by
  cases n with
  | zero=>simp only [if_true,add_zero];exact cornerScalarPoly_recurrence_zero hσ
  | succ n=>
    rw [if_neg (by omega),Nat.add_sub_cancel]
    cases n with
    | zero=>exact cornerScalarPoly_recurrence_one hσ
    | succ n=>exact cornerScalarPoly_recurrence_high σ n

end R587
