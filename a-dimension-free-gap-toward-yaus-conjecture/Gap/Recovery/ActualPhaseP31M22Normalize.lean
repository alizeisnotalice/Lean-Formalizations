module
public import Gap.Recovery.ActualPhaseP31M22CostSum

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace

theorem actual_P31_M21_normalized_bound {s C h D K M:ℝ}
    (hs:0<s)(hC:0<C)(hh:h∈Ioc 0 1)(hD:0≤D)(hK:0≤K)(hM:0≤M):
    ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*gainExponent))*ENNReal.ofReal K+
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*(s*M))))≤
      ENNReal.ofReal (2*(transportConstant C*K+D*M)*h^gainExponent):=by
  have hd:0≤transportConstant C:=by unfold transportConstant massConstant;positivity
  have he:0≤gainExponent:=by norm_num [gainExponent]
  have hR:0≤h^gainExponent:=Real.rpow_nonneg hh.1.le _
  have hB:h^gainExponent≤1:=by simpa only [Real.one_rpow] using Real.rpow_le_rpow hh.1.le hh.2 he
  have hR₂:0≤h^(2*gainExponent):=Real.rpow_nonneg hh.1.le _
  have hR₃:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.1.le _
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
  rw [←ENNReal.ofReal_mul (by positivity :0≤s^2),
    ←ENNReal.ofReal_mul (by positivity :0≤s^2*(transportConstant C*h^(2*gainExponent))),
    ←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_mul (by norm_num :0≤(2:ℝ)),←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hP:h^(2*gainExponent)≤h^gainExponent:=by
    rw [show (2:ℝ)*gainExponent=gainExponent+gainExponent by ring,Real.rpow_add hh.1]
    exact mul_le_of_le_one_left hR hB
  have hQ:D*s*h^(49/100:ℝ)*(s*M)=s^2*(D*M*h^gainExponent):=by unfold gainExponent;ring
  rw [hQ,show s^2*(transportConstant C*h^(2*gainExponent))*K=s^2*(transportConstant C*K*h^(2*gainExponent)) by ring]
  have hS:s⁻¹^2*(2*(s^2*(transportConstant C*K*h^(2*gainExponent))+s^2*(D*M*h^gainExponent)))=
      2*(transportConstant C*K*h^(2*gainExponent)+D*M*h^gainExponent):=by field_simp [hs.ne'] <;> ring
  rw [hS]
  have hN:=mul_le_mul_of_nonneg_left hP (mul_nonneg hd hK)
  nlinarith only [hN]

theorem actual_P31_M22_coeff_normalized {M δ s c C K₀ K₁ K₂ K₃ K₄ K₅ K₆:ℝ}
    (hs:0<s)(hδ:0<δ)(hM:0≤M)(hc:0<c)(hcc:c≤C)
    (h₀:0≤K₀)(h₁:0≤K₁)(h₂:0≤K₂)(h₃:0≤K₃)(h₄:0≤K₄)(h₅:0≤K₅)(h₆:0≤K₆):
    let H:=commonBandLength c C
    (∑k:Fin 7,ENNReal.ofReal (actualP31M22CostCoeff M δ s C k)*
      (![ENNReal.ofReal (s*K₀),2*ENNReal.ofReal H*ENNReal.ofReal (s*K₁),
        ENNReal.ofReal H*ENNReal.ofReal K₂,ENNReal.ofReal K₃,
        ENNReal.ofReal K₄,ENNReal.ofReal (s*K₅),ENNReal.ofReal K₆]:Fin 7→ℝ≥0∞) k)=
      ENNReal.ofReal (4*M*K₀+8*M*H*K₁+4*M*massConstant C*H*K₂+
        (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*K₃+
        (8*M+M^2)*K₄+M*δ⁻¹*K₅+4*δ⁻¹*M^2*K₆):=by
  intro H
  have hH:0≤H:=commonBandLength_nonneg hc hcc
  have hC:0≤massConstant C:=by unfold massConstant;have hC:=hc.trans_le hcc;positivity
  simp only [Fin.sum_univ_succ,Fin.sum_univ_one,actualP31M22CostCoeff,Matrix.cons_val_zero,Matrix.cons_val_succ]
  change ENNReal.ofReal (4*M*s⁻¹)*ENNReal.ofReal (s*K₀)+
    (ENNReal.ofReal (4*M*s⁻¹)*(2*ENNReal.ofReal H*ENNReal.ofReal (s*K₁))+
    (ENNReal.ofReal (4*M*massConstant C)*(ENNReal.ofReal H*ENNReal.ofReal K₂)+
    (ENNReal.ofReal (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*ENNReal.ofReal K₃+
    (ENNReal.ofReal (8*M+M^2)*ENNReal.ofReal K₄+
    (ENNReal.ofReal (M*δ⁻¹*s⁻¹)*ENNReal.ofReal (s*K₅)+
    (ENNReal.ofReal (4*δ⁻¹*M^2)*ENNReal.ofReal K₆+0))))))=_
  rw [add_zero,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
  repeat' rw [←ENNReal.ofReal_mul (by positivity)]
  repeat' rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hs.ne',hδ.ne']
  <;> ring
end YauGap.Recovery
