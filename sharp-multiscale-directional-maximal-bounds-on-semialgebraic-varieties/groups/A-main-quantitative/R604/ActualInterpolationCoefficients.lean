module
public import R604.PublicPaperVocabulary
public import R604.ActualInterpolationPowerKernels
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_interp_coeff_high {A p t:ℝ}(hA:0<A)(hp:1<p)(ht:0<t):
    ENNReal.ofReal (2*A)/ENNReal.ofReal t*ENNReal.ofReal (p*t^(p-1))=
      ENNReal.ofReal (2*A*p)*ENNReal.ofReal (t^(p-2)):=by
  rw [←ENNReal.ofReal_div_of_pos ht,←ENNReal.ofReal_mul (by positivity:0≤2*A/t),
    ←ENNReal.ofReal_mul (by positivity:0≤2*A*p)]
  apply congrArg ENNReal.ofReal
  have H:t^(p-1)=t^(p-2)*t:=by
    calc
      _=t^(p-2)*t^(1:ℝ):=by rw [←Real.rpow_add ht];congr 1;ring
      _=_:=by rw [Real.rpow_one]
  rw [H]
  field_simp

theorem actual_interp_coeff_low {B p t:ℝ}(hB:0<B)(hp:1<p)(ht:0<t):
    ENNReal.ofReal (4*B^2)/(ENNReal.ofReal t)^2*ENNReal.ofReal (p*t^(p-1))=
      ENNReal.ofReal (4*B^2*p)*ENNReal.ofReal (t^(p-3)):=by
  rw [←ENNReal.ofReal_pow ht.le,←ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht),
    ←ENNReal.ofReal_mul (by positivity:0≤4*B^2/t^2),
    ←ENNReal.ofReal_mul (by positivity:0≤4*B^2*p)]
  apply congrArg ENNReal.ofReal
  have H:t^(p-1)=t^(p-3)*t^2:=by rw [←Real.rpow_two t,←Real.rpow_add ht];congr 1 <;> ring
  rw [H];field_simp

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualInterpPowerConstant

theorem actual_interp_balanced_coeff {A B p:ℝ}(hA:0<A)(hB:0<B)(hp:1<p)(hp2:p<2):
    let L:=A/B^2
    2*A*p*(L^(1-p)/(p-1))+4*B^2*p*(L^(2-p)/(2-p))=
      actualInterpPowerConstant p*A^(2-p)*B^(2*p-2):=by
  dsimp [actualInterpPowerConstant]
  have hB2:0<B^2:=sq_pos_of_pos hB
  rw [Real.div_rpow hA.le hB2.le,Real.div_rpow hA.le hB2.le]
  have HH:∀q:ℝ,(B^2)^q=B^(2*q):=by intro q;rw [←Real.rpow_two,←Real.rpow_mul hB.le]
  rw [HH,HH]
  have H1:A*A^(1-p)=A^(2-p):=by
    calc
      _=A^(1:ℝ)*A^(1-p):=congrArg (fun z:ℝ=>z*A^(1-p)) (Real.rpow_one _).symm
      _=_:=by rw [←Real.rpow_add hA];congr 1;ring
  have H2:(B^(2*(1-p)))⁻¹=B^(2*p-2):=by rw [←Real.rpow_neg hB.le];congr 1;ring
  have H3:B^2*(B^(2*(2-p)))⁻¹=B^(2*p-2):=by
    rw [←Real.rpow_neg hB.le,←Real.rpow_two B,←Real.rpow_add hB];congr 1;ring
  calc
    _=(2*p/(p-1))*(A*A^(1-p))*(B^(2*(1-p)))⁻¹+
      (4*p/(2-p))*A^(2-p)*(B^2*(B^(2*(2-p)))⁻¹):=by ring
    _=_:=by rw [H1,H2,H3];ring

end
end R604
