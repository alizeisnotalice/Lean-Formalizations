module
public import R532.ActualAnnularGlobalWeight
public import R532.ActualRowIntegral
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Classical Topology
noncomputable section

def diagonalSoftTimeWeight (δ x y:ℝ):ℝ:=actualPowerRow x y*(1+|y-x|/δ)^(-3/2:ℝ)
theorem diagonalSoftTimeWeight_nonneg {δ:ℝ}(hδ:0<δ)(x y:ℝ):0≤diagonalSoftTimeWeight δ x y:=by
  unfold diagonalSoftTimeWeight
  exact mul_nonneg (actualPowerRow_nonneg _ _) (Real.rpow_nonneg (by positivity) _)
theorem diagonalSoftTimeWeight_le_power {δ:ℝ}(hδ:0<δ)(x y:ℝ):diagonalSoftTimeWeight δ x y≤actualPowerRow x y:=by
  unfold diagonalSoftTimeWeight
  exact mul_le_of_le_one_right (actualPowerRow_nonneg _ _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith[div_nonneg (abs_nonneg (y-x)) hδ.le]) (by norm_num))
theorem diagonalSoftTimeWeight_measurable (δ:ℝ):Measurable (fun z:ℝ×ℝ=>diagonalSoftTimeWeight δ z.1 z.2):=by
  unfold diagonalSoftTimeWeight actualPowerRow
  fun_prop

def diagonalSoftTimeWeightBase (y:ℝ):ℝ:=diagonalSoftTimeWeight 1 0 y

theorem diagonalSoftTimeWeightBase_integrable:Integrable diagonalSoftTimeWeightBase:=by
  let A:=Icc (-1:ℝ) 1
  have hA:MeasurableSet A:=measurableSet_Icc
  have hM:Measurable diagonalSoftTimeWeightBase:=(diagonalSoftTimeWeight_measurable 1).comp (measurable_const.prodMk measurable_id)
  have hN:∀y,0≤diagonalSoftTimeWeightBase y:=diagonalSoftTimeWeight_nonneg (by norm_num) 0
  have hNear:IntegrableOn diagonalSoftTimeWeightBase A:=by
    refine ⟨hM.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    apply lt_of_le_of_lt _ (show ENNReal.ofReal (3*Real.sqrt 2)<⊤ from ENNReal.ofReal_lt_top)
    calc
      _≤∫⁻y in A,ENNReal.ofReal (actualPowerRow 0 y):=lintegral_mono (fun y=>by rw[Real.norm_of_nonneg (hN y)];exact ENNReal.ofReal_le_ofReal (diagonalSoftTimeWeight_le_power (by norm_num) 0 y))
      _≤_:=actualPowerRow_bound A hA 0 (by norm_num) (by unfold A;rw[Real.volume_Icc];norm_num)
  have hFar:IntegrableOn diagonalSoftTimeWeightBase Aᶜ:=by
    change Integrable diagonalSoftTimeWeightBase (volume.restrict Aᶜ)
    apply (show Integrable (fun x:ℝ=>2*(1+x^2)⁻¹) (volume.restrict Aᶜ) from (integrable_inv_one_add_sq.const_mul 2).integrableOn).mono' hM.aestronglyMeasurable
    filter_upwards[ae_restrict_mem hA.compl] with y hy
    have hy1:1≤|y|:=by
      by_contra! H
      exact hy (abs_le.mp H.le)
    have hP:actualPowerRow 0 y≤1:=by
      unfold actualPowerRow
      rw[sub_zero,←one_div,div_le_one (Real.sqrt_pos.mpr (by linarith))]
      exact (by simpa only[Real.sqrt_one] using Real.sqrt_le_sqrt hy1)
    have hW:diagonalSoftTimeWeightBase y≤2*(1+y^2)⁻¹:=by
      have hy0 : 0 < |y| := by linarith
      unfold diagonalSoftTimeWeightBase diagonalSoftTimeWeight actualPowerRow
      rw[sub_zero,div_one,Real.sqrt_eq_rpow,←Real.rpow_neg hy0.le]
      have H: (1+|y|)^(-3/2:ℝ)≤|y|^(-3/2:ℝ):=
        Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by norm_num)
      calc
        _≤|y|^(-(1/2):ℝ)*|y|^(-3/2:ℝ):=mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg _) _)
        _=|y|^(-2:ℝ):=by rw[←Real.rpow_add hy0];congr 1;norm_num
        _≤_:=by
          rw[Real.rpow_neg hy0.le,Real.rpow_two,sq_abs,←one_div,←one_div,mul_one_div]
          apply (div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hy0)) (by positivity)).mpr
          nlinarith[pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hy1 2,sq_abs y]
    rw[Real.norm_of_nonneg (hN y)]
    exact hW
  have H:=hNear.union hFar
  rw[union_compl_self,integrableOn_univ] at H
  exact H

theorem diagonalSoftTimeWeight_scale {δ:ℝ}(hδ:0<δ)(x y:ℝ):
    diagonalSoftTimeWeight δ x y=(Real.sqrt δ)⁻¹*diagonalSoftTimeWeightBase ((y-x)/δ):=by
  unfold diagonalSoftTimeWeightBase diagonalSoftTimeWeight actualPowerRow
  rw[sub_zero,div_one,abs_div,abs_of_pos hδ,Real.sqrt_div (abs_nonneg _)]
  by_cases h:y=x
  · simp[h]
  have hz:Real.sqrt |y-x|≠0:=Real.sqrt_ne_zero'.mpr (abs_pos.mpr (sub_ne_zero.mpr h))
  have hd:Real.sqrt δ≠0:=Real.sqrt_ne_zero'.mpr hδ
  field_simp
end
end R532
