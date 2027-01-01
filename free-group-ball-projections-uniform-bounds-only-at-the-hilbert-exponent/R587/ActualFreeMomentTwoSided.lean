module
public import R587.ActualFreeMomentInterpolation
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem positive_rpow_recover {X Y u v:ℝ}(hX:0<X)(hY:0<Y)(hu:0<u)
    (H:1≤X^u*Y^v):Y^(-v/u)≤X:=by
  have hYv:0<Y^v:=Real.rpow_pos_of_pos hY _
  have he:Y^(-v)≤X^u:=by
    rw [Real.rpow_neg hY.le,←one_div]
    exact (div_le_iff₀ hYv).mpr H
  have hp:=Real.rpow_le_rpow (Real.rpow_nonneg hY.le _) he (one_div_nonneg.mpr hu.le)
  rw [←Real.rpow_mul hY.le,←Real.rpow_mul hX.le] at hp
  have hu1:u*(1/u)=1:=by field_simp
  rw [hu1,Real.rpow_one] at hp
  simpa only [div_eq_mul_inv,one_mul] using hp

theorem freeMoment_small_lower (τ:RealTracialState A){D:A}(hD:0≤D)(hm:τ D=1)
    {R a:ℝ}(hR:1≤R)(h₂:τ (D^2)=R)(ha:0<a)(ha1:a<1):
    R^(a-1)≤freeMoment τ D a:=by
  let t:ℝ:=(1-a)/(2-a)
  have hden:0<2-a:=by linarith
  have ht:0<t:=div_pos (by linarith) hden
  have ht1:t<1:=(div_lt_one hden).mpr (by linarith)
  have he:(1-t)*a+t*2=1:=by dsimp [t];field_simp;ring
  have H:=freeMoment_logconvex τ hD hm ha (show 0<(2:ℝ) by norm_num) ⟨ht.le,ht1.le⟩
  rw [he,freeMoment_one τ hD,freeMoment_two τ hD,hm,h₂] at H
  have H' := positive_rpow_recover (freeMoment_pos τ hD hm ha) (show 0<R by linarith)
    (show 0<1-t by linarith) H
  have hExp:-t/(1-t)=a-1:=by
    dsimp [t]
    field_simp [show 2-a≠0 by linarith]
    ring
  rwa [hExp] at H'

theorem freeMoment_large_upper (τ:RealTracialState A){D:A}(hD:0≤D)(hm:τ D=1)
    {R a:ℝ}(h₂:τ (D^2)=R)(ha:1≤a)(ha2:a≤2):
    freeMoment τ D a≤R^(a-1):=by
  have ht:a-1∈Icc 0 1:=⟨by linarith,by linarith⟩
  have H:=freeMoment_logconvex τ hD hm (show 0<(1:ℝ) by norm_num) (show 0<(2:ℝ) by norm_num) ht
  have he:(1-(a-1))*1+(a-1)*2=a:=by ring
  rw [he,freeMoment_one τ hD,freeMoment_two τ hD,hm,h₂,Real.one_rpow,one_mul] at H
  exact H

theorem freeMoment_large_lower (τ:RealTracialState A){D:A}(hD:0≤D)(hm:τ D=1)
    {R a C:ℝ}(hR:1≤R)(hC:0<C)(ha:1<a)(hSmall:freeMoment τ D (1/2)≤C*R^(-1/2:ℝ)):
    C^(-2*(a-1))*R^(a-1)≤freeMoment τ D a:=by
  let t:ℝ:=1/(2*a-1)
  have hden:0<2*a-1:=by linarith
  have ht:0<t:=one_div_pos.mpr hden
  have ht1:t<1:=(div_lt_one hden).mpr (by linarith)
  have he:(1-t)*(1/2)+t*a=1:=by dsimp [t];field_simp;ring
  have H:=freeMoment_logconvex τ hD hm (show 0<(1/2:ℝ) by norm_num) (show 0<a by linarith)
    ⟨ht.le,ht1.le⟩
  rw [he,freeMoment_one τ hD,hm] at H
  have hR₀:0<R:=by linarith
  have hY:0<C*R^(-1/2:ℝ):=mul_pos hC (Real.rpow_pos_of_pos hR₀ _)
  have HH:1≤(C*R^(-1/2:ℝ))^(1-t)*(freeMoment τ D a)^t:=
    H.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (freeMoment_pos τ hD hm (by norm_num:0<(1/2:ℝ))).le
      hSmall (by linarith)) (Real.rpow_nonneg (freeMoment_pos τ hD hm (by linarith:0<a)).le _))
  have H' :=positive_rpow_recover (freeMoment_pos τ hD hm (by linarith:0<a)) hY ht (by simpa only [mul_comm] using HH)
  have hExp:-(1-t)/t=-2*(a-1):=by dsimp [t];field_simp;ring
  rw [hExp,Real.mul_rpow hC.le (Real.rpow_nonneg hR₀.le _),←Real.rpow_mul hR₀.le] at H'
  have he':(-1/2:ℝ)*(-2*(a-1))=a-1:=by ring
  rwa [he'] at H'

end R587
