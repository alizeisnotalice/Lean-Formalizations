module
public import Gap.Recovery.Section8.ActualM23TransportMarkerUniform
@[expose] public noncomputable section
namespace YauGap.Recovery
open scoped ENNReal
theorem M23_split_final_algebra {s δ D₁ D₂ h K K₁:ℝ}(hs:0<s)(hδ:0<δ)(hD₁:0≤D₁)(hD₂:0≤D₂)(hh:0≤h)(hK:0≤K)(hK₁:0≤K₁)(R:ℝ≥0∞):
    let P:=ENNReal.ofReal (D₂*h^(49/100:ℝ)*K₁)
    8*(2*(P+R))+ENNReal.ofReal (D₁*h^(49/100:ℝ)*K)+
      (8*ENNReal.ofReal s*((ENNReal.ofReal (δ*s))⁻¹*(2*(P+R)))+ENNReal.ofReal (D₁*h^(49/100:ℝ)*K))≤
    ENNReal.ofReal (2*(2*D₁+8*(1+δ⁻¹)*D₂)*h^(49/100:ℝ)*(K+K₁))+
      16*(1+ENNReal.ofReal δ⁻¹)*R:=by
  intro P
  have hInv:ENNReal.ofReal s*(ENNReal.ofReal (δ*s))⁻¹=ENNReal.ofReal δ⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (mul_pos hδ hs),←ENNReal.ofReal_mul hs.le]
    congr 1;field_simp [hδ.ne',hs.ne']
  have hA:8*ENNReal.ofReal s*((ENNReal.ofReal (δ*s))⁻¹*(2*(P+R)))=8*(ENNReal.ofReal δ⁻¹*(2*(P+R))):=by
    rw [mul_assoc (8:ℝ≥0∞),←mul_assoc (ENNReal.ofReal s),hInv]
  rw [hA]
  have hAlg:8*(2*(P+R))+ENNReal.ofReal (D₁*h^(49/100:ℝ)*K)+(8*(ENNReal.ofReal δ⁻¹*(2*(P+R)))+ENNReal.ofReal (D₁*h^(49/100:ℝ)*K))=
    (2*ENNReal.ofReal (D₁*h^(49/100:ℝ)*K)+16*(1+ENNReal.ofReal δ⁻¹)*P)+16*(1+ENNReal.ofReal δ⁻¹)*R:=by ring
  rw [hAlg]
  apply add_le_add_left
  unfold P
  have hK':0≤D₁*h^(49/100:ℝ)*K:=mul_nonneg (mul_nonneg hD₁ (Real.rpow_nonneg hh _)) hK
  have hP':0≤D₂*h^(49/100:ℝ)*K₁:=mul_nonneg (mul_nonneg hD₂ (Real.rpow_nonneg hh _)) hK₁
  have hE:(16:ℝ≥0∞)*(1+ENNReal.ofReal δ⁻¹)*ENNReal.ofReal (D₂*h^(49/100:ℝ)*K₁)=ENNReal.ofReal (16*(1+δ⁻¹)*(D₂*h^(49/100:ℝ)*K₁)):=by
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hδ.le),←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ)),←ENNReal.ofReal_mul (mul_nonneg (by norm_num) (add_nonneg zero_le_one (inv_nonneg.mpr hδ.le)))]
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),hE,
    ←ENNReal.ofReal_add (mul_nonneg (by norm_num) hK') (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (inv_nonneg.mpr hδ.le))) hP')]
  apply ENNReal.ofReal_le_ofReal
  have hH:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh _
  nlinarith only [mul_nonneg (mul_nonneg hD₁ hH) hK₁,mul_nonneg (mul_nonneg hD₂ hH) hK,
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) hD₂) hH) hK,mul_nonneg (mul_nonneg hD₁ hH) hK]
end YauGap.Recovery
