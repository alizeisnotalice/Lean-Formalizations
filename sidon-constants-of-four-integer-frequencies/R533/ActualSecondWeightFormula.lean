module
public import R533.ActualSecondRowBridge

@[expose] public section
namespace R533.Actual
open Complex Finset Real
open scoped BigOperators ComplexConjugate
noncomputable section

theorem numericSecondV_freq(i j:Fin 4):numericSecondV i j=(numericSecondRoots j)^(secondFreq i):=numericSecondV_actual i j

theorem numericSecondSign_actual(i:Fin 4):numericSecondSign i=(secondSigns i:ℂ):=by fin_cases i <;> norm_num[numericSecondSign,secondSigns]

theorem numericSecond_P_at_root(j:Fin 4):secondP secondY (numericSecondRoots j)=∑i,(secondPCoeff secondY i:ℂ)*numericSecondV i j:=by
  simp only[numericSecondV_freq,Fin.sum_univ_four,secondPCoeff,secondFreq,secondP,Matrix.cons_val_zero,Matrix.cons_val_succ]
  change _=1*numericSecondRoots j^0+((2*secondX secondY:ℝ):ℂ)*numericSecondRoots j^1+
    ((-secondW secondY:ℝ):ℂ)*numericSecondRoots j^2+((-secondY:ℝ):ℂ)*numericSecondRoots j^4
  push_cast
  ring

theorem numericSecond_P_norm(j:Fin 4):‖secondP secondY (numericSecondRoots j)‖=Real.sqrt (secondQ secondY):=by
  have H:=second_sos secondY secondY_spec.2 (numericSecondRoots j) (numericSecond_root_unit j)
  rw[numericSecond_root_Z_zero,norm_zero,zero_pow (by decide),mul_zero,add_zero] at H
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw[Real.sq_sqrt second_parameters_positive.2.2.2.1.le]
  exact H

theorem secondMass_eq_value_Q:secondMass secondY=secondValue*Real.sqrt (secondQ secondY):=by
  have hW:0≤secondMass secondY:=by
    unfold secondMass
    obtain ⟨hy,hx,hw,_⟩:=second_parameters_positive
    positivity
  apply (sq_eq_sq₀ hW (by unfold secondValue;positivity)).1
  rw[mul_pow,Real.sq_sqrt second_parameters_positive.2.2.2.1.le]
  unfold secondValue
  rw[Real.sq_sqrt second_parameters_positive.2.2.2.2.le]
  exact second_mass_identity secondY secondY_spec.2

theorem numericSecond_power_product(i k j:Fin 4):
    numericSecondV i j*conj (numericSecondV k j)=numericSecondRoots j^((secondFreq i:ℤ)-(secondFreq k:ℤ)):=by
  rw[numericSecondV_freq,numericSecondV_freq]
  let z:=numericSecondRoots j
  have hZ:z≠0:=norm_ne_zero_iff.mp (by change ‖numericSecondRoots j‖≠0;rw[numericSecond_root_unit];norm_num)
  have hU:‖z^(secondFreq k)‖=1:=by rw[norm_pow];change ‖numericSecondRoots j‖^_ = _;rw[numericSecond_root_unit,one_pow]
  rw[←Complex.inv_eq_conj hU,zpow_sub₀ hZ,zpow_natCast,zpow_natCast,div_eq_mul_inv]

def numericSecondFormulaWeight(j:Fin 4):ℂ:=
  ((secondMass secondY/secondQ secondY:ℝ):ℂ)*(numericSecondMu j:ℂ)*conj (secondP secondY (numericSecondRoots j))

theorem numericSecond_formula_interpolates(i:Fin 4):
    ∑j,numericSecondV i j*numericSecondFormulaWeight j=numericSecondSign i:=by
  let A:ℂ:=((secondMass secondY/secondQ secondY:ℝ):ℂ)
  have hM(k:Fin 4):∑j,(numericSecondMu j:ℂ)*(numericSecondV i j*conj (numericSecondV k j))=
      (secondMoment secondY ((secondFreq i:ℤ)-(secondFreq k:ℤ)).natAbs:ℂ):=by
    simp_rw[numericSecond_power_product]
    change numericSecondMomentC _=_
    apply numericSecondMomentC_actual
    fin_cases i <;> fin_cases k <;> decide
  have hQ:secondQ secondY≠0:=second_parameters_positive.2.2.2.1.ne'
  have hId:=second_moment_identity secondY secondY_spec.2 i
  calc
    _=A*(∑k,(secondPCoeff secondY k:ℂ)*(∑j,(numericSecondMu j:ℂ)*(numericSecondV i j*conj (numericSecondV k j)))):=by
      unfold numericSecondFormulaWeight
      change (∑j,numericSecondV i j*(A*(numericSecondMu j:ℂ)*conj (secondP secondY (numericSecondRoots j))))=_
      simp only[numericSecond_P_at_root,map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
      rw[Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=A*(∑k,(secondPCoeff secondY k:ℂ)*(secondMoment secondY ((secondFreq i:ℤ)-(secondFreq k:ℤ)).natAbs:ℂ)):=by simp_rw[hM]
    _=numericSecondSign i:=by
      rw[numericSecondSign_actual]
      unfold A
      push_cast
      have hQc:(secondQ secondY:ℂ)≠0:=by exact_mod_cast hQ
      have H:(secondMass secondY:ℂ)*(∑k,(secondPCoeff secondY k:ℂ)*(secondMoment secondY ((secondFreq i:ℤ)-(secondFreq k:ℤ)).natAbs:ℂ))=
        (secondQ secondY:ℂ)*(secondSigns i:ℂ):=by exact_mod_cast hId
      field_simp
      linear_combination H

theorem numericSecondWeight_formula(j:Fin 4):numericSecondWeight j=numericSecondFormulaWeight j:=by
  rw[numericSecondWeight_actual]
  simp_rw[←numericSecond_formula_interpolates,Finset.mul_sum]
  rw[Finset.sum_comm]
  simp_rw[←mul_assoc,←Finset.sum_mul,numericSecond_inv_left]
  simp

def numericSecondLambda(j:Fin 4):ℝ:=‖numericSecondWeight j‖

theorem numericSecondLambda_eq(j:Fin 4):numericSecondLambda j=secondValue*numericSecondMu j:=by
  unfold numericSecondLambda
  rw[numericSecondWeight_formula]
  unfold numericSecondFormulaWeight
  have hMass:0<secondMass secondY:=by
    unfold secondMass
    obtain ⟨hy,hx,hw,_⟩:=second_parameters_positive
    positivity
  rw[norm_mul,norm_mul,Complex.norm_conj,numericSecond_P_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (numericSecondMu_pos j),abs_of_pos (div_pos hMass second_parameters_positive.2.2.2.1),
    secondMass_eq_value_Q]
  have H:=Real.sq_sqrt second_parameters_positive.2.2.2.1.le
  have hQ:secondQ secondY≠0:=second_parameters_positive.2.2.2.1.ne'
  field_simp [hQ]
  linear_combination (secondValue*numericSecondMu j)*H

theorem numericSecondLambda_sum:∑j,numericSecondLambda j=secondValue:=by
  simp_rw[numericSecondLambda_eq,←Finset.mul_sum,numericSecondMu_sum,mul_one]

theorem numericSecondLambda_div(j:Fin 4):
    (numericSecondLambda j:ℂ)/numericSecondWeight j=secondP secondY (numericSecondRoots j)/(Real.sqrt (secondQ secondY):ℂ):=by
  have hMu:0<numericSecondMu j:=numericSecondMu_pos j
  have hQ:=second_parameters_positive.2.2.2.1
  have hRoot:0<Real.sqrt (secondQ secondY):=Real.sqrt_pos.mpr hQ
  have hC:0<secondValue:=Real.sqrt_pos.mpr second_parameters_positive.2.2.2.2
  let P:=secondP secondY (numericSecondRoots j)
  have hP:‖P‖=Real.sqrt (secondQ secondY):=numericSecond_P_norm j
  have hPP:P*conj P=(secondQ secondY:ℂ):=by
    rw[Complex.mul_conj,←Complex.sq_norm,hP,Real.sq_sqrt hQ.le]
  have hPc:conj P≠0:=by
    apply norm_ne_zero_iff.mp
    rw[Complex.norm_conj,hP]
    exact hRoot.ne'
  rw[numericSecondLambda_eq,numericSecondWeight_formula]
  unfold numericSecondFormulaWeight
  rw[secondMass_eq_value_Q]
  push_cast
  change ((secondValue:ℂ)*(numericSecondMu j:ℂ))/
      ((secondValue:ℂ)*(Real.sqrt (secondQ secondY):ℂ)/(secondQ secondY:ℂ)*(numericSecondMu j:ℂ)*conj P)=
      P/(Real.sqrt (secondQ secondY):ℂ)
  have hsq:(Real.sqrt (secondQ secondY):ℂ)^2=(secondQ secondY:ℂ):=by exact_mod_cast Real.sq_sqrt hQ.le
  field_simp
  linear_combination -hPP

def numericSecondD(i:Fin 4):ℝ:=secondSigns i*secondPCoeff secondY i/Real.sqrt (secondQ secondY)

theorem numericSecond_weighted_column(i:Fin 4):∑j,(numericSecondLambda j:ℂ)*numericSecondR j i=(numericSecondD i:ℂ):=by
  simp_rw[numericSecondR_actual]
  have hEq:∀j:Fin 4,(numericSecondLambda j:ℂ)*(numericSecondInv j i*numericSecondSign i/numericSecondWeight j)=
      ((numericSecondLambda j:ℂ)/numericSecondWeight j)*numericSecondInv j i*numericSecondSign i:=by intro;ring
  simp_rw[hEq,numericSecondLambda_div,numericSecond_P_at_root]
  unfold numericSecondD
  push_cast
  rw[←Finset.sum_mul]
  have he:∀j:Fin 4,((∑i',(secondPCoeff secondY i':ℂ)*numericSecondV i' j)/(Real.sqrt (secondQ secondY):ℂ))*numericSecondInv j i=
    (∑i',(secondPCoeff secondY i':ℂ)*(numericSecondV i' j*numericSecondInv j i))/(Real.sqrt (secondQ secondY):ℂ):=by
      intro j
      rw[div_mul_eq_mul_div,Finset.sum_mul]
      apply congrArg (·/(Real.sqrt (secondQ secondY):ℂ))
      apply Finset.sum_congr rfl
      intro k _
      ring
  simp_rw[he,←Finset.sum_div]
  rw[Finset.sum_comm]
  simp_rw[←Finset.mul_sum,numericSecond_inv_right,mul_ite,mul_one,mul_zero]
  simp
  rw[numericSecondSign_actual]
  ring

end
end R533.Actual
