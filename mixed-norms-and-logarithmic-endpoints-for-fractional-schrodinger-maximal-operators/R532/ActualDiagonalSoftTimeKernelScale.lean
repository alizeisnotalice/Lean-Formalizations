module
public import R532.ActualDiagonalSoftTimeKernelWeight
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Classical Topology
noncomputable section

theorem diagonalSoftTimeWeight_row {δ:ℝ}(hδ:0<δ)(x:ℝ):
    Integrable (diagonalSoftTimeWeight δ x) ∧
    (∫y,diagonalSoftTimeWeight δ x y)=Real.sqrt δ*(∫y,diagonalSoftTimeWeightBase y):=by
  let r:=δ⁻¹
  have hr:0<r:=inv_pos.mpr hδ
  have hA:Integrable (fun y=>diagonalSoftTimeWeightBase (r*y)):=(integrable_comp_mul_left_iff _ hr.ne').mpr diagonalSoftTimeWeightBase_integrable
  have hB:Integrable (fun y=>diagonalSoftTimeWeightBase (r*(y-x))):=by
    simpa only[Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-x)).integrable_comp_of_integrable hA
  have he:diagonalSoftTimeWeight δ x=fun y=>(Real.sqrt δ)⁻¹*diagonalSoftTimeWeightBase (r*(y-x)):=by
    funext y
    rw[diagonalSoftTimeWeight_scale hδ,div_eq_inv_mul]
  refine ⟨he ▸ hB.const_mul _,?_⟩
  rw[he,integral_const_mul]
  have hInt:(∫y,diagonalSoftTimeWeightBase (r*(y-x)))=∫y,diagonalSoftTimeWeightBase (r*y):=by
    simpa only[Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-x)).integral_comp
        (Homeomorph.addRight _).measurableEmbedding (fun y:ℝ=>diagonalSoftTimeWeightBase (r*y))
  rw[hInt,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr),smul_eq_mul,show r⁻¹=δ by simp[r],←mul_assoc]
  have hS:Real.sqrt δ≠0:=Real.sqrt_ne_zero'.mpr hδ
  have he':(Real.sqrt δ)⁻¹*δ=Real.sqrt δ:=by
    calc
      _=(Real.sqrt δ)⁻¹*(Real.sqrt δ)^2:=by rw[Real.sq_sqrt hδ.le]
      _=_:=by field_simp
  rw[he']

theorem diagonalSoftTimeWeight_row_bound {δ:ℝ}(hδ:0<δ)(x:ℝ):
    (∫⁻ y,ENNReal.ofReal (diagonalSoftTimeWeight δ x y))=
      ENNReal.ofReal (Real.sqrt δ*(∫y,diagonalSoftTimeWeightBase y)):=by
  obtain ⟨hI,hInt⟩:=diagonalSoftTimeWeight_row hδ x
  rw[←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (diagonalSoftTimeWeight_nonneg hδ x)),hInt]

theorem diagonalSoftTimeWeight_compare {δ:ℝ}(hδ:0<δ){x y z:ℝ}
    (hy:x≠y)(hz:x≠z)(h:|z-x|≤2*|y-x|):
    diagonalSoftTimeWeight δ x y≤8*diagonalSoftTimeWeight δ x z:=by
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
  have hD':(1+|y-x|/δ)^(-3/2:ℝ)≤4*(1+|z-x|/δ)^(-3/2:ℝ):=by
    have H:=Real.rpow_le_rpow_of_nonpos (show 0<1+|z-x|/δ by positivity) hD (show (-3/2:ℝ)≤0 by norm_num)
    rw[Real.mul_rpow (by norm_num:0≤(2:ℝ)) (by positivity)] at H
    have h2:(2:ℝ)^(-3/2:ℝ)≥1/4:=by
      calc
        (1/4:ℝ)=(2:ℝ)^(-2:ℝ):=by rw[Real.rpow_neg (by norm_num),Real.rpow_two];norm_num
        _≤_:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    nlinarith only[H,mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (show 0≤1+|y-x|/δ by positivity) (-3/2))]
  unfold diagonalSoftTimeWeight actualPowerRow
  exact (mul_le_mul hS' hD' (Real.rpow_nonneg (by positivity) _) (by positivity)).trans_eq (by ring)
end
end R532
