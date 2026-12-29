module
public import R532.ActualDiagonalTimeKernelWeight
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Classical Topology
noncomputable section

theorem diagonalTimeWeight_row {δ:ℝ}(hδ:0<δ)(x:ℝ):
    Integrable (diagonalTimeWeight δ x) ∧
    (∫y,diagonalTimeWeight δ x y)=Real.sqrt δ*(∫y,diagonalTimeWeightBase y):=by
  let r:=δ⁻¹
  have hr:0<r:=inv_pos.mpr hδ
  have hA:Integrable (fun y=>diagonalTimeWeightBase (r*y)):=(integrable_comp_mul_left_iff _ hr.ne').mpr diagonalTimeWeightBase_integrable
  have hB:Integrable (fun y=>diagonalTimeWeightBase (r*(y-x))):=by
    simpa only[Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-x)).integrable_comp_of_integrable hA
  have he:diagonalTimeWeight δ x=fun y=>(Real.sqrt δ)⁻¹*diagonalTimeWeightBase (r*(y-x)):=by
    funext y
    rw[diagonalTimeWeight_scale hδ,div_eq_inv_mul]
  refine ⟨he ▸ hB.const_mul _,?_⟩
  rw[he,integral_const_mul]
  have hInt:(∫y,diagonalTimeWeightBase (r*(y-x)))=∫y,diagonalTimeWeightBase (r*y):=by
    simpa only[Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-x)).integral_comp
        (Homeomorph.addRight _).measurableEmbedding (fun y:ℝ=>diagonalTimeWeightBase (r*y))
  rw[hInt,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr),smul_eq_mul,show r⁻¹=δ by simp[r],←mul_assoc]
  have hS:Real.sqrt δ≠0:=Real.sqrt_ne_zero'.mpr hδ
  have he':(Real.sqrt δ)⁻¹*δ=Real.sqrt δ:=by
    calc
      _=(Real.sqrt δ)⁻¹*(Real.sqrt δ)^2:=by rw[Real.sq_sqrt hδ.le]
      _=_:=by field_simp
  rw[he']

theorem diagonalTimeWeight_row_bound {δ:ℝ}(hδ:0<δ)(x:ℝ):
    (∫⁻ y,ENNReal.ofReal (diagonalTimeWeight δ x y))=
      ENNReal.ofReal (Real.sqrt δ*(∫y,diagonalTimeWeightBase y)):=by
  obtain ⟨hI,hInt⟩:=diagonalTimeWeight_row hδ x
  rw[←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (diagonalTimeWeight_nonneg hδ x)),hInt]

theorem diagonalTimeWeight_compare {δ:ℝ}(hδ:0<δ){x y z:ℝ}
    (hy:x≠y)(hz:x≠z)(h:|z-x|≤2*|y-x|):
    diagonalTimeWeight δ x y≤8*diagonalTimeWeight δ x z:=by
  have hY : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hy.symm)
  have hZ : 0 < |z-x| := abs_pos.mpr (sub_ne_zero.mpr hz.symm)
  have hS:Real.sqrt |z-x|≤2*Real.sqrt |y-x|:=by
    rw[show 2*Real.sqrt |y-x|=Real.sqrt (4*|y-x|) by rw[Real.sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num]
    exact Real.sqrt_le_sqrt (h.trans (by linarith))
  have hD:1+|z-x|/δ≤2*(1+|y-x|/δ):=by
    have H:=div_le_div_of_nonneg_right h hδ.le
    rw[mul_div_assoc] at H
    linarith
  have hS':(Real.sqrt |y-x|)⁻¹≤2*(Real.sqrt |z-x|)⁻¹:=by
    rw[←one_div,←one_div,mul_one_div]
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr hY) (Real.sqrt_pos.mpr hZ)).mpr (by simpa using hS)
  have hD':(1+|y-x|/δ)^(-2:ℝ)≤4*(1+|z-x|/δ)^(-2:ℝ):=by
    rw[Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),Real.rpow_two,Real.rpow_two,←one_div,←one_div,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H:=pow_le_pow_left₀ (show 0≤1+|z-x|/δ by positivity) hD 2
    nlinarith only[H]
  unfold diagonalTimeWeight actualPowerRow
  exact (mul_le_mul hS' hD' (Real.rpow_nonneg (by positivity) _) (by positivity)).trans_eq (by ring)
end
end R532
