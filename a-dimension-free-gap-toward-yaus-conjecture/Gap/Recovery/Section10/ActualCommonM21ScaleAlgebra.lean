module
public import Gap.Recovery.Section10.ActualCommonM21Accumulated
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving

theorem commonM21_accumulated_scale_algebra {c C D s h M K:ℝ}(hc:0<c)(hcc:c≤C)(hD:0≤D)(hs:0<s)
    (hh:h∈Ioc 0 1)(hM:0≤M)(hK:0≤K):
    ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*residence c C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K+
      ENNReal.ofReal (D*s*h^(49/100:ℝ)*(s*M))))≤ENNReal.ofReal ((2*(transportConstant C*residence c C*K+D*M))*h^(49/100:ℝ)):=by
  have hC:0<C:=hc.trans_le hcc
  have hTr:0≤transportConstant C:=by unfold transportConstant massConstant;positivity
  have hR:=residence_nonneg hc hcc
  have hpow:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.1.le _
  have hp₂:0≤h^(2*Comparison.gainExponent):=Real.rpow_nonneg hh.1.le _
  have hp:h^(2*Comparison.gainExponent)≤h^(49/100:ℝ):=Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by unfold Comparison.gainExponent;norm_num)
  rw [←ENNReal.ofReal_mul (sq_nonneg s),←ENNReal.ofReal_mul (by positivity :0≤s^2*(transportConstant C*residence c C*h^(2*Comparison.gainExponent))),
    ←ENNReal.ofReal_add (by positivity :0≤s^2*(transportConstant C*residence c C*h^(2*Comparison.gainExponent))*K)
      (by positivity :0≤D*s*h^(49/100:ℝ)*(s*M)),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num :0≤(2:ℝ)),←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he:s⁻¹^2*(2*(s^2*(transportConstant C*residence c C*h^(2*Comparison.gainExponent))*K+D*s*h^(49/100:ℝ)*(s*M)))=
      2*(transportConstant C*residence c C*K*h^(2*Comparison.gainExponent)+D*M*h^(49/100:ℝ)):=by field_simp [hs.ne'] <;> ring
  rw [he]
  calc
    _≤2*(transportConstant C*residence c C*K*h^(49/100:ℝ)+D*M*h^(49/100:ℝ)):=mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity :0≤transportConstant C*residence c C*K)) (le_refl (D*M*h^(49/100:ℝ)))) (by norm_num)
    _=_:=by ring
end YauGap.Recovery
