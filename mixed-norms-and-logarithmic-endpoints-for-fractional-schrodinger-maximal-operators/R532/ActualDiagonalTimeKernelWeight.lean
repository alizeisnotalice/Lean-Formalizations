module
public import R532.ActualAnnularGlobalWeight
public import R532.ActualRowIntegral
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Classical Topology
noncomputable section

def diagonalTimeWeight (δ x y:ℝ):ℝ:=actualPowerRow x y*(1+|y-x|/δ)^(-2:ℝ)
theorem diagonalTimeWeight_nonneg {δ:ℝ}(hδ:0<δ)(x y:ℝ):0≤diagonalTimeWeight δ x y:=by
  unfold diagonalTimeWeight
  exact mul_nonneg (actualPowerRow_nonneg _ _) (Real.rpow_nonneg (by positivity) _)
theorem diagonalTimeWeight_le_power {δ:ℝ}(hδ:0<δ)(x y:ℝ):diagonalTimeWeight δ x y≤actualPowerRow x y:=by
  unfold diagonalTimeWeight
  exact mul_le_of_le_one_right (actualPowerRow_nonneg _ _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith[div_nonneg (abs_nonneg (y-x)) hδ.le]) (by norm_num))
theorem diagonalTimeWeight_measurable (δ:ℝ):Measurable (fun z:ℝ×ℝ=>diagonalTimeWeight δ z.1 z.2):=by
  unfold diagonalTimeWeight actualPowerRow
  fun_prop

def diagonalTimeWeightBase (y:ℝ):ℝ:=diagonalTimeWeight 1 0 y

theorem diagonalTimeWeightBase_integrable:Integrable diagonalTimeWeightBase:=by
  let A:=Icc (-1:ℝ) 1
  have hA:MeasurableSet A:=measurableSet_Icc
  have hM:Measurable diagonalTimeWeightBase:=(diagonalTimeWeight_measurable 1).comp (measurable_const.prodMk measurable_id)
  have hN:∀y,0≤diagonalTimeWeightBase y:=diagonalTimeWeight_nonneg (by norm_num) 0
  have hNear:IntegrableOn diagonalTimeWeightBase A:=by
    refine ⟨hM.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    apply lt_of_le_of_lt _ (show ENNReal.ofReal (3*Real.sqrt 2)<⊤ from ENNReal.ofReal_lt_top)
    calc
      _≤∫⁻y in A,ENNReal.ofReal (actualPowerRow 0 y):=lintegral_mono (fun y=>by rw[Real.norm_of_nonneg (hN y)];exact ENNReal.ofReal_le_ofReal (diagonalTimeWeight_le_power (by norm_num) 0 y))
      _≤_:=actualPowerRow_bound A hA 0 (by norm_num) (by unfold A;rw[Real.volume_Icc];norm_num)
  have hFar:IntegrableOn diagonalTimeWeightBase Aᶜ:=by
    change Integrable diagonalTimeWeightBase (volume.restrict Aᶜ)
    apply (show Integrable (fun x:ℝ=>(1+x^2)⁻¹) (volume.restrict Aᶜ) from integrable_inv_one_add_sq.integrableOn).mono' hM.aestronglyMeasurable
    filter_upwards[ae_restrict_mem hA.compl] with y hy
    have hy1:1≤|y|:=by
      by_contra! H
      exact hy (abs_le.mp H.le)
    have hP:actualPowerRow 0 y≤1:=by
      unfold actualPowerRow
      rw[sub_zero,←one_div,div_le_one (Real.sqrt_pos.mpr (by linarith))]
      exact (by simpa only[Real.sqrt_one] using Real.sqrt_le_sqrt hy1)
    have hW:diagonalTimeWeightBase y≤(1+y^2)⁻¹:=by
      unfold diagonalTimeWeightBase diagonalTimeWeight
      rw[sub_zero,div_one,Real.rpow_neg (by positivity),Real.rpow_two]
      refine (mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) hP).trans ?_
      rw[←one_div,←one_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [abs_nonneg y,sq_abs y]
    rw[Real.norm_of_nonneg (hN y)]
    exact hW
  have H:=hNear.union hFar
  rw[union_compl_self,integrableOn_univ] at H
  exact H

theorem diagonalTimeWeight_scale {δ:ℝ}(hδ:0<δ)(x y:ℝ):
    diagonalTimeWeight δ x y=(Real.sqrt δ)⁻¹*diagonalTimeWeightBase ((y-x)/δ):=by
  unfold diagonalTimeWeightBase diagonalTimeWeight actualPowerRow
  rw[sub_zero,div_one,abs_div,abs_of_pos hδ,Real.sqrt_div (abs_nonneg _)]
  by_cases h:y=x
  · simp[h]
  have hz:Real.sqrt |y-x|≠0:=Real.sqrt_ne_zero'.mpr (abs_pos.mpr (sub_ne_zero.mpr h))
  have hd:Real.sqrt δ≠0:=Real.sqrt_ne_zero'.mpr hδ
  field_simp
end
end R532
