module
public import R533.ActualSecondRootBridge

@[expose] public section
namespace R533.Actual
open Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable section

def numericSecondMu:Fin 4→ℝ:=
  let a:=(ivC2-ivMean)/(2*(ivC2-ivC1))
  let b:=(ivMean-ivC1)/(2*(ivC2-ivC1))
  ![a,b,a,b]

theorem numericSecondMu_pos(j:Fin 4):0<numericSecondMu j:=by
  have h:=numericSecond_cos_order
  have hd:0<2*(ivC2-ivC1):=by linarith[h.2.1,h.2.2.1]
  fin_cases j
  · exact div_pos (by linarith[h.2.2.1]) hd
  · exact div_pos (by linarith[h.2.1]) hd
  · exact div_pos (by linarith[h.2.2.1]) hd
  · exact div_pos (by linarith[h.2.1]) hd

theorem numericSecondMu_sum:∑j,numericSecondMu j=1:=by
  have h:=numericSecond_cos_order
  have hd:ivC2-ivC1≠0:=by linarith[h.2.1,h.2.2.1]
  rw[Fin.sum_univ_four]
  change (ivC2-ivMean)/(2*(ivC2-ivC1))+(ivMean-ivC1)/(2*(ivC2-ivC1))+
    (ivC2-ivMean)/(2*(ivC2-ivC1))+(ivMean-ivC1)/(2*(ivC2-ivC1))=1
  field_simp
  ring

theorem numericSecondMu_mean:∑j,numericSecondMu j*numericSecondCos j=ivMean:=by
  have h:=numericSecond_cos_order
  have hd:ivC2-ivC1≠0:=by linarith[h.2.1,h.2.2.1]
  rw[Fin.sum_univ_four]
  change (ivC2-ivMean)/(2*(ivC2-ivC1))*ivC1+(ivMean-ivC1)/(2*(ivC2-ivC1))*ivC2+
    (ivC2-ivMean)/(2*(ivC2-ivC1))*ivC1+(ivMean-ivC1)/(2*(ivC2-ivC1))*ivC2=ivMean
  field_simp
  ring

def numericSecondMomentC(n:ℤ):ℂ:=∑j,(numericSecondMu j:ℂ)*(numericSecondRoots j)^n

theorem numericSecondMomentC_conj(n:ℤ):conj (numericSecondMomentC n)=numericSecondMomentC n:=by
  unfold numericSecondMomentC
  rw[Fin.sum_univ_four,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
  have h02:numericSecondMu 0=numericSecondMu 2:=rfl
  have h13:numericSecondMu 1=numericSecondMu 3:=rfl
  have h20:conj (numericSecondRoots 2)=numericSecondRoots 0:=by rw[numericSecond_root_conj0];simp
  have h31:conj (numericSecondRoots 3)=numericSecondRoots 1:=by rw[numericSecond_root_conj1];simp
  have hc0:conj (numericSecondRoots 0)=numericSecondRoots 2:=numericSecond_root_conj0.symm
  have hc1:conj (numericSecondRoots 1)=numericSecondRoots 3:=numericSecond_root_conj1.symm
  have H0:conj ((numericSecondRoots 0)^n)=(numericSecondRoots 2)^n:=(map_zpow₀ (starRingEnd ℂ) _ _).trans (congrArg (·^n) hc0)
  have H1:conj ((numericSecondRoots 1)^n)=(numericSecondRoots 3)^n:=(map_zpow₀ (starRingEnd ℂ) _ _).trans (congrArg (·^n) hc1)
  have H2:conj ((numericSecondRoots 2)^n)=(numericSecondRoots 0)^n:=(map_zpow₀ (starRingEnd ℂ) _ _).trans (congrArg (·^n) h20)
  have H3:conj ((numericSecondRoots 3)^n)=(numericSecondRoots 1)^n:=(map_zpow₀ (starRingEnd ℂ) _ _).trans (congrArg (·^n) h31)
  simp only[Complex.conj_ofReal,H0,H1,H2,H3,h02,h13]
  ring

theorem numericSecondMomentC_real(n:ℤ):numericSecondMomentC n=((numericSecondMomentC n).re:ℂ):=by
  have H:=congrArg Complex.im (numericSecondMomentC_conj n)
  simp at H
  apply Complex.ext <;> simp <;> linarith

theorem numericSecondMomentC_neg(n:ℤ):numericSecondMomentC (-n)=numericSecondMomentC n:=by
  rw[←numericSecondMomentC_conj n]
  unfold numericSecondMomentC
  simp only[map_sum,map_mul,Complex.conj_ofReal,map_zpow,zpow_neg]
  apply Finset.sum_congr rfl
  intro j _
  rw[Complex.inv_eq_conj (by rw[norm_zpow,numericSecond_root_unit,one_zpow] : ‖(numericSecondRoots j)^n‖=1)]

theorem numericSecondMomentC_zero:numericSecondMomentC 0=1:=by
  unfold numericSecondMomentC
  simp only[zpow_zero,mul_one,←Complex.ofReal_sum,numericSecondMu_sum,Complex.ofReal_one]

theorem numericSecondMomentC_one:numericSecondMomentC 1=(ivMean:ℂ):=by
  rw[numericSecondMomentC_real]
  unfold numericSecondMomentC
  simp only[zpow_one,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,numericSecond_root_re,numericSecondMu_mean]

theorem numericSecondCos_quad(j:Fin 4):4*(numericSecondCos j)^2+2*ivX*numericSecondCos j+ivK-2=0:=by
  fin_cases j
  all_goals first | exact numericSecond_c1_quad | exact numericSecond_c2_quad

theorem numericSecond_root_sq_re(j:Fin 4):((numericSecondRoots j)^2).re=
    2*(numericSecondCos j)^2-1:=by
  have H:=congrArg Complex.re (numericSecond_root_quadratic j)
  simp only[Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,Complex.mul_im,zero_mul,mul_zero,add_zero,sub_zero,Complex.one_re,Complex.zero_re,numericSecond_root_re] at H
  nlinarith

theorem numericSecondMomentC_two:numericSecondMomentC 2=(secondMoment₂ secondY:ℂ):=by
  rw[numericSecondMomentC_real]
  have hD(j:Fin 4):2*(numericSecondCos j)^2-1= -ivX*numericSecondCos j-ivK/2:=by
    nlinarith[numericSecondCos_quad j]
  have hSum:(numericSecondMomentC 2).re= -ivX*ivMean-ivK/2:=by
    unfold numericSecondMomentC
    simp only[Complex.re_sum,zpow_ofNat,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
       numericSecond_root_sq_re,hD]
    simp_rw[mul_sub,Finset.sum_sub_distrib,show ∀j:Fin 4,numericSecondMu j*(-ivX*numericSecondCos j)=
      -ivX*(numericSecondMu j*numericSecondCos j) by intro;ring,←Finset.mul_sum,
      show ∀j:Fin 4,numericSecondMu j*(ivK/2)=(ivK/2)*numericSecondMu j by intro;ring,
      ←Finset.mul_sum,numericSecondMu_mean,numericSecondMu_sum,mul_one]
  rw[hSum,ivX_actual,ivK_actual,ivMean_actual]
  unfold secondMoment₂
  rfl

theorem numericSecond_root_Z_zpow(j:Fin 4):
    (numericSecondRoots j)^4+(ivX:ℂ)*(numericSecondRoots j)^3+
    (ivK:ℂ)*(numericSecondRoots j)^2+(ivX:ℂ)*(numericSecondRoots j)+1=0:=by
  have H:=numericSecond_root_Z_zero j
  unfold secondZ at H
  rw[←ivX_actual,←ivK_actual] at H
  linear_combination H

theorem numericSecond_root_third(j:Fin 4):numericSecondRoots j^3=
    -(ivX:ℂ)*numericSecondRoots j^2-(ivK:ℂ)*numericSecondRoots j-(ivX:ℂ)-(numericSecondRoots j)⁻¹:=by
  let z:=numericSecondRoots j
  have h0:z≠0:=norm_ne_zero_iff.mp (by change ‖numericSecondRoots j‖≠0;rw[numericSecond_root_unit];norm_num)
  have H:=numericSecond_root_Z_zpow j
  change z^4+(ivX:ℂ)*z^3+(ivK:ℂ)*z^2+(ivX:ℂ)*z+1=0 at H
  change z^3=-(ivX:ℂ)*z^2-(ivK:ℂ)*z-(ivX:ℂ)-z⁻¹
  apply (mul_left_cancel₀ h0)
  field_simp
  linear_combination H

theorem numericSecondMomentC_three:numericSecondMomentC 3=(secondMoment₃ secondY:ℂ):=by
  have hRec:numericSecondMomentC 3=-(ivX:ℂ)*numericSecondMomentC 2-(ivK:ℂ)*numericSecondMomentC 1-
      (ivX:ℂ)*numericSecondMomentC 0-numericSecondMomentC (-1):=by
    unfold numericSecondMomentC
    simp only[zpow_ofNat,zpow_one,zpow_zero,zpow_neg,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw[numericSecond_root_third]
    ring
  rw[hRec,numericSecondMomentC_neg,numericSecondMomentC_one,numericSecondMomentC_two,numericSecondMomentC_zero,
    ivX_actual,ivK_actual,ivMean_actual]
  push_cast
  unfold secondMoment₃
  push_cast
  ring

theorem numericSecondMomentC_four:numericSecondMomentC 4=(secondMoment₄ secondY:ℂ):=by
  have hRec:numericSecondMomentC 4=-(ivX:ℂ)*numericSecondMomentC 3-(ivK:ℂ)*numericSecondMomentC 2-
      (ivX:ℂ)*numericSecondMomentC 1-numericSecondMomentC 0:=by
    unfold numericSecondMomentC
    simp only[zpow_ofNat,zpow_one,zpow_zero,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have H:=numericSecond_root_Z_zpow j
    linear_combination (numericSecondMu j:ℂ)*H
  rw[hRec,numericSecondMomentC_one,numericSecondMomentC_two,numericSecondMomentC_three,numericSecondMomentC_zero,
    ivX_actual,ivK_actual,ivMean_actual]
  unfold secondMoment₄
  push_cast
  ring

theorem numericSecondMomentC_actual {n:ℤ}(hn:n.natAbs≤4):
    numericSecondMomentC n=(secondMoment secondY n.natAbs:ℂ):=by
  have he:n= (n.natAbs:ℤ)∨n=-(n.natAbs:ℤ):=by omega
  rcases he with h|h
  · nth_rw 1 [h]
    interval_cases m:n.natAbs <;> first | exact numericSecondMomentC_zero | (simpa[secondMoment,ivMean_actual] using numericSecondMomentC_one) | exact numericSecondMomentC_two | exact numericSecondMomentC_three | exact numericSecondMomentC_four
  · nth_rw 1 [h]
    rw[numericSecondMomentC_neg]
    interval_cases m:n.natAbs <;> first | exact numericSecondMomentC_zero | (simpa[secondMoment,ivMean_actual] using numericSecondMomentC_one) | exact numericSecondMomentC_two | exact numericSecondMomentC_three | exact numericSecondMomentC_four

end
end R533.Actual
