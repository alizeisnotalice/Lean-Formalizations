module
public import R533.ActualSecondLocalMatrix

@[expose] public section
namespace R533.Actual
open Complex Real Finset
open scoped BigOperators
noncomputable section

theorem numericSecond_local_interpolates(δ:Fin 4→ℝ)(i:Fin 4):
    ∑j,numericSecondWeight j*secondLocalRow numericSecondR δ j*numericSecondV i j=
      numericSecondSign i*cis (δ i):=by
  unfold secondLocalRow
  simp_rw[Finset.mul_sum,Finset.sum_mul]
  rw[Finset.sum_comm]
  have he(j k:Fin 4):numericSecondWeight j*(numericSecondR j k*cis (δ k))*numericSecondV i j=
    (numericSecondSign k*cis (δ k))*(numericSecondV i j*numericSecondInv j k):=by
    rw[numericSecondR_actual]
    have h:=numericSecondWeight_ne_zero j
    field_simp
  simp_rw[he,←Finset.mul_sum,numericSecond_inv_right,mul_ite,mul_one,mul_zero]
  simp

theorem actual_second_eta_dual(eta:Fin 2→ℝ)(ht:secondEtaNorm eta≤1/2):
    dualBound (fourTuple 1 2 4) (fun i=>numericSecondSign i*cis (secondBApply eta i)) secondValue:=by
  let w:Fin 4→ℂ:=fun j=>numericSecondWeight j*secondLocalRow numericSecondR (secondBApply eta) j
  have hw:∑j,‖w j‖≤secondValue:=by
    unfold w
    simp_rw[norm_mul]
    exact secondLocal_weights_norm eta ht
  have h:=dualBound_atomic secondFreq numericSecondRoots w (fun j=>(numericSecond_root_unit j).le) secondValue hw
  have he:(fun i=>∑j,w j*(numericSecondRoots j)^(secondFreq i))=
      (fun i=>numericSecondSign i*cis (secondBApply eta i)):=by
    funext i
    simp_rw[←numericSecondV_freq]
    exact numericSecond_local_interpolates _ i
  rw[he] at h
  exact h

def secondAApply(δ:Fin 4→ℝ):Fin 2→ℝ:=![δ 0-2*δ 1+δ 2,δ 0-2*δ 2+δ 3]

theorem secondAB(eta:Fin 2→ℝ):secondAApply (secondBApply eta)=eta:=by
  funext i
  fin_cases i
  · change secondBApply eta 0-2*secondBApply eta 1+secondBApply eta 2=eta 0
    unfold secondBApply
    change (233/1000:ℝ)*eta 0+(214/1000:ℝ)*eta 1-2*((-323/1000:ℝ)*eta 0+(-7/1000:ℝ)*eta 1)+
      ((121/1000:ℝ)*eta 0+(-228/1000:ℝ)*eta 1)=eta 0
    ring
  · change secondBApply eta 0-2*secondBApply eta 2+secondBApply eta 3=eta 1
    unfold secondBApply
    change (233/1000:ℝ)*eta 0+(214/1000:ℝ)*eta 1-2*((121/1000:ℝ)*eta 0+(-228/1000:ℝ)*eta 1)+
      ((9/1000:ℝ)*eta 0+(330/1000:ℝ)*eta 1)=eta 1
    ring

theorem actual_second_local_dual(δ:Fin 4→ℝ)(ht:secondEtaNorm (secondAApply δ)≤1/2):
    dualBound (fourTuple 1 2 4) (fun i=>numericSecondSign i*cis (δ i)) secondValue:=by
  let η:=secondAApply δ
  let Δ:=secondBApply η
  let a:=δ 0-Δ 0
  let b:=δ 1-Δ 1-a
  have hAB:=secondAB η
  have h0:=congrFun hAB 0
  have h1:=congrFun hAB 1
  change Δ 0-2*Δ 1+Δ 2=δ 0-2*δ 1+δ 2 at h0
  change Δ 0-2*Δ 2+Δ 3=δ 0-2*δ 2+δ 3 at h1
  have hEq(i:Fin 4):δ i=Δ i+a+(fourTuple 1 2 4 i:ℝ)*b:=by
    fin_cases i
    · change δ 0=Δ 0+a+(fourTuple 1 2 4 0:ℝ)*b;rw[show (fourTuple 1 2 4 0:ℝ)=0 by norm_num[fourTuple]];unfold a;ring
    · change δ 1=Δ 1+a+(fourTuple 1 2 4 1:ℝ)*b;rw[show (fourTuple 1 2 4 1:ℝ)=1 by norm_num[fourTuple]];unfold b;ring
    · change δ 2=Δ 2+a+(fourTuple 1 2 4 2:ℝ)*b;rw[show (fourTuple 1 2 4 2:ℝ)=2 by norm_num[fourTuple]];unfold a b;linarith
    · change δ 3=Δ 3+a+(fourTuple 1 2 4 3:ℝ)*b;rw[show (fourTuple 1 2 4 3:ℝ)=4 by norm_num[fourTuple]];unfold a b;linarith
  have h:=actual_second_eta_dual η ht
  have H:dualBound (fourTuple 1 2 4) (fun i=>cis a*cis b^(fourTuple 1 2 4 i)*(numericSecondSign i*cis (Δ i))) secondValue:=
    (dualBound_rotate _ _ _ (cis_norm a) (cis_norm b)).mpr h
  convert H using 1
  funext i
  rw[hEq i,cis_add,cis_add,cis_zpow]
  ring

theorem circleRational_arctan(t:ℝ):circleRational t=cis (2*Real.arctan t):=by
  have hs:0<Real.sqrt (1+t^2):=Real.sqrt_pos.2 (by positivity)
  have he:(Real.sqrt (1+t^2))^2=1+t^2:=Real.sq_sqrt (by positivity)
  have hd:1+t^2≠0:=by positivity
  unfold circleRational
  apply (div_eq_iff (circleDen_ne_zero t)).2
  unfold circleDen
  apply Complex.ext
  · rw[Complex.mul_re,cis_re]
    have him:(cis (2*Real.arctan t)).im=Real.sin (2*Real.arctan t):=by
      unfold cis
      rw[Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
      simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_one,zero_add,add_zero]
    rw[him,Real.cos_two_mul,Real.sin_two_mul,Real.cos_arctan,Real.sin_arctan]
    simp[Complex.mul_re,Complex.mul_im]
    field_simp
    nlinarith
  · rw[Complex.mul_im,cis_re]
    have him:(cis (2*Real.arctan t)).im=Real.sin (2*Real.arctan t):=by
      unfold cis
      rw[Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
      simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_one,zero_add,add_zero]
    rw[him,Real.cos_two_mul,Real.sin_two_mul,Real.cos_arctan,Real.sin_arctan]
    simp[Complex.mul_re,Complex.mul_im]
    field_simp
    nlinarith

theorem actual_special_local_upper(t v:ℝ)(h:16*t^2+4*v^2≤1/4):
    dualBound (fourTuple 1 2 4) (specialDualTarget 1 t v) secondValue:=by
  let δ:Fin 4→ℝ:=![0,2*Real.arctan t,0,2*Real.arctan v]
  have hT:(Real.arctan t)^2≤t^2:=by
    rw[←sq_abs (Real.arctan t),←sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_arctan_le_abs 2
  have hV:(Real.arctan v)^2≤v^2:=by
    rw[←sq_abs (Real.arctan v),←sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_arctan_le_abs 2
  have ht:secondEtaNorm (secondAApply δ)≤1/2:=by
    apply le_of_sq_le_sq _ (by norm_num)
    rw[secondEtaNorm_sq]
    change (0-2*(2*Real.arctan t)+0)^2+(0-2*0+2*Real.arctan v)^2≤(1/2:ℝ)^2
    nlinarith
  have H:=actual_second_local_dual δ ht
  have he:(fun i=>numericSecondSign i*cis (δ i))=specialDualTarget 1 t v:=by
    funext i
    fin_cases i <;> simp[numericSecondSign,δ,specialDualTarget,cis_zero,circleRational_arctan]
  rw[he] at H
  exact H

theorem actual_second_sidon: sidonConstant (fourTuple 1 2 4)=secondValue:=by
  apply le_antisymm _ actual_second_sidon_lower
  apply actual_special_upper_of_local secondValue_bounds.1.le
  intro t v _ _ _ _ ho
  exact actual_special_local_upper t v ho

end
end R533.Actual
