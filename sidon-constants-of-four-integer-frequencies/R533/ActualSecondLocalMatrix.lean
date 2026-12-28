module
public import R533.ActualSecondMatrixBounds

@[expose] public section
namespace R533.Actual
open Real Finset
open scoped BigOperators
noncomputable section

def secondBApply(eta:Fin 2→ℝ)(i:Fin 4):ℝ:=secondB i 0*eta 0+secondB i 1*eta 1

def secondEtaNorm(eta:Fin 2→ℝ):ℝ:=Real.sqrt (eta 0^2+eta 1^2)

theorem secondEtaNorm_sq(eta:Fin 2→ℝ):(secondEtaNorm eta)^2=eta 0^2+eta 1^2:=Real.sq_sqrt (by positivity)

theorem dot_two_sq_le (a b x y:ℝ):(a*x+b*y)^2≤(a^2+b^2)*(x^2+y^2):=by nlinarith[sq_nonneg (a*y-b*x)]

theorem secondBApply_sq(eta:Fin 2→ℝ)(i:Fin 4):
    (secondBApply eta i)^2≤(secondB i 0^2+secondB i 1^2)*(secondEtaNorm eta)^2:=by
  rw[secondEtaNorm_sq]
  exact dot_two_sq_le _ _ _ _

theorem secondBApply_abs(eta:Fin 2→ℝ)(i:Fin 4):
    |secondBApply eta i|≤(34/100:ℝ)*secondEtaNorm eta:=by
  have ht:0≤secondEtaNorm eta:=Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw[sq_abs,mul_pow]
  exact (secondBApply_sq eta i).trans (mul_le_mul_of_nonneg_right (secondB_row_bound i).le (sq_nonneg _))

theorem secondLocal_linearIm(eta:Fin 2→ℝ)(j:Fin 4):
    |∑i,(numericSecondR j i).im*secondBApply eta i|≤(63/100:ℝ)*secondEtaNorm eta:=by
  have ht:0≤secondEtaNorm eta:=Real.sqrt_nonneg _
  have he:(∑i,(numericSecondR j i).im*secondBApply eta i)=
      (∑i,(numericSecondR j i).im*secondB i 0)*eta 0+(∑i,(numericSecondR j i).im*secondB i 1)*eta 1:=by
    unfold secondBApply
    simp_rw[mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul]
  rw[he]
  apply le_of_sq_le_sq _ (by positivity)
  rw[sq_abs,mul_pow,secondEtaNorm_sq]
  exact (dot_two_sq_le _ _ _ _).trans (mul_le_mul_of_nonneg_right (numericSecondRBIm_bound j).le (by positivity))

theorem secondLocal_linearRe(eta:Fin 2→ℝ)(j:Fin 4):
    |∑i,(numericSecondR j i).re*secondBApply eta i|≤(1/100:ℝ)*secondEtaNorm eta:=by
  have ht:0≤secondEtaNorm eta:=Real.sqrt_nonneg _
  have he:(∑i,(numericSecondR j i).re*secondBApply eta i)=
      (∑i,(numericSecondR j i).re*secondB i 0)*eta 0+(∑i,(numericSecondR j i).re*secondB i 1)*eta 1:=by
    unfold secondBApply
    simp_rw[mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul]
  rw[he]
  apply le_of_sq_le_sq _ (by positivity)
  rw[sq_abs,mul_pow,secondEtaNorm_sq]
  exact (dot_two_sq_le _ _ _ _).trans (mul_le_mul_of_nonneg_right (numericSecondRBRe_bound j).le (by positivity))

theorem secondLocal_quad(eta:Fin 2→ℝ)(j:Fin 4):
    ∑i,‖numericSecondR j i‖*(secondBApply eta i)^2≤(54/100:ℝ)*(secondEtaNorm eta)^2:=by
  calc
    _≤∑i,‖numericSecondR j i‖*((secondB i 0^2+secondB i 1^2)*(secondEtaNorm eta)^2):=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (secondBApply_sq eta i) (norm_nonneg _)
    _=(∑i,‖numericSecondR j i‖*(secondB i 0^2+secondB i 1^2))*(secondEtaNorm eta)^2:=by
      simp_rw[←mul_assoc,←Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (numericSecondQuad_bound j).le (sq_nonneg _)

theorem secondLocal_gram(eta:Fin 2→ℝ):
    (7/100:ℝ)*(secondEtaNorm eta)^2≤∑i,numericSecondD i*(secondBApply eta i)^2:=by
  let a:=ivGram00
  let b:=ivGram01
  let c:=ivGram11
  let x:=eta 0
  let y:=eta 1
  have ha:0<a:=numericSecondGram_Pos
  have hd:0<a*c-b*b:=numericSecondGram_det
  have hId:a*(a*x^2+2*b*x*y+c*y^2)=(a*x+b*y)^2+(a*c-b*b)*y^2:=by ring
  have h0:0≤a*x^2+2*b*x*y+c*y^2:=by
    apply nonneg_of_mul_nonneg_left _ ha
    rw[mul_comm,hId]
    positivity
  unfold a b c x y at h0
  rw[ivGram00_actual,ivGram01_actual,ivGram11_actual] at h0
  rw[secondEtaNorm_sq]
  have he:100*(∑i,numericSecondD i*(secondBApply eta i)^2)-(7:ℝ)*(eta 0^2+eta 1^2)=
      (100*(∑i,numericSecondD i*secondB i 0*secondB i 0)-7)*eta 0^2+
      2*(100*(∑i,numericSecondD i*secondB i 0*secondB i 1)-0)*eta 0*eta 1+
      (100*(∑i,numericSecondD i*secondB i 1*secondB i 1)-7)*eta 1^2:=by
    unfold secondBApply
    rw[Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four]
    ring
  linarith

theorem numericSecondD_nonneg(i:Fin 4):0≤numericSecondD i:=by
  obtain ⟨hy,hx,hw,hQ,_⟩:=second_parameters_positive
  fin_cases i <;> unfold numericSecondD <;> norm_num [secondPCoeff,secondSigns] <;> positivity

theorem numericSecondD_sum:∑i,numericSecondD i=secondValue:=by
  unfold numericSecondD
  rw[←Finset.sum_div,Fin.sum_univ_four]
  have he:secondSigns 0*secondPCoeff secondY 0+secondSigns 1*secondPCoeff secondY 1+
    secondSigns 2*secondPCoeff secondY 2+secondSigns 3*secondPCoeff secondY 3=secondMass secondY:=by
    simp[secondSigns,secondPCoeff,secondMass] <;> ring
  rw[he,secondMass_eq_value_Q]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr second_parameters_positive.2.2.2.1).ne'

theorem secondLocal_weights_norm(eta:Fin 2→ℝ)(ht:secondEtaNorm eta≤1/2):
    ∑j,numericSecondLambda j*‖secondLocalRow numericSecondR (secondBApply eta) j‖≤secondValue:=by
  have hR(j:Fin 4):∑i,numericSecondR j i=1:=by
    simp_rw[numericSecondR_actual,←Finset.sum_div,←numericSecondWeight_actual,div_self (numericSecondWeight_ne_zero j)]
  have hRe(i:Fin 4):∑j,numericSecondLambda j*(numericSecondR j i).re=numericSecondD i:=by
    have H:=congrArg Complex.re (numericSecond_weighted_column i)
    simpa[Complex.re_sum,Complex.mul_re] using H
  have hIm(i:Fin 4):∑j,numericSecondLambda j*(numericSecondR j i).im=0:=by
    have H:=congrArg Complex.im (numericSecond_weighted_column i)
    simpa[Complex.im_sum,Complex.mul_im] using H
  apply secondLocal_weighted_norm_bound numericSecondR (secondBApply eta) numericSecondLambda numericSecondD
    secondValue (secondEtaNorm eta) (Real.sqrt_nonneg _) ht secondValue_bounds.2.le (fun _=>norm_nonneg _) numericSecondLambda_sum
    numericSecondD_nonneg numericSecondD_sum _ hR (secondLocal_linearIm eta) (secondLocal_linearRe eta) (secondLocal_quad eta)
    hRe hIm (secondLocal_gram eta)
  intro i
  exact (secondBApply_abs eta i).trans (by linarith)

end
end R533.Actual
