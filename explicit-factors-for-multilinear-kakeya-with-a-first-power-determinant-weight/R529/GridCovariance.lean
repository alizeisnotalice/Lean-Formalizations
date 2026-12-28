module
public import R529.GridMeans

@[expose] public section
namespace R529
open Set MeasureTheory Finset Filter
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

lemma walsh_abs {ι:Type*}[Fintype ι][DecidableEq ι](a b:Bits ι):|walsh a b|=1:=by
  have h:=walsh_sq a b
  nlinarith [sq_abs (walsh a b),abs_nonneg (walsh a b)]

lemma tensorCoeff_integral_formula {n N:ℕ}(f:(Fin n→ℝ)→E)(a:TensorBits n N):
    tensorCoeff (boxMean f) a=
      ∑x:TensorBits n N,walsh ((tensorBitEquiv n N).symm a) ((tensorBitEquiv n N).symm x) •
        ∫y in bitBox x,f y:=by
  rw [tensorCoeff_formula,tensor_card_measure,smul_sum]
  apply sum_congr rfl
  intro x hx
  rw [←boxMean_mass f x,smul_smul,smul_smul,mul_comm]

lemma tensorCoeff_inner_bound {n N:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)
    (a:TensorBits n N)(v:E):
    |inner ℝ v (tensorCoeff (boxMean f) a)|≤∫x in unitCube n,|inner ℝ v (f x)|:=by
  rw [tensorCoeff_integral_formula,inner_sum]
  simp_rw [real_inner_smul_right]
  have hI(x:TensorBits n N):inner ℝ v (∫y in bitBox x,f y)=∫y in bitBox x,inner ℝ v (f y):=
    ((innerSL ℝ v).integral_comp_comm (continuous_bitBox_integrable hf x)).symm
  simp_rw [hI]
  calc
    _≤∑x:TensorBits n N,|walsh ((tensorBitEquiv n N).symm a) ((tensorBitEquiv n N).symm x) *
      ∫y in bitBox x,inner ℝ v (f y)|:=abs_sum_le_sum_abs _ _
    _≤∑x:TensorBits n N,∫y in bitBox x,|inner ℝ v (f y)|:=by
      apply sum_le_sum;intro x hx
      rw [abs_mul,walsh_abs,one_mul]
      exact abs_integral_le_integral_abs
    _=_:=by
      symm
      exact integral_bitBoxes (continuous_unitCube_integrable (((innerSL ℝ v).continuous.comp hf).abs))

lemma cube_abs_mean_square {n:ℕ}{g:(Fin n→ℝ)→ℝ}(hg:Continuous g):
    (∫x in unitCube n,|g x|)^2≤∫x in unitCube n,g x^2:=by
  let μ:Measure (Fin n→ℝ):=volume.restrict (unitCube n)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ,unitCube_volume];exact ENNReal.one_lt_top⟩
  have hM:(μ Set.univ).toReal=1:=by dsimp [μ];rw [Measure.restrict_apply_univ,unitCube_volume,ENNReal.toReal_one]
  have hI:Integrable (fun x=>|g x|) μ:=continuous_unitCube_integrable hg.abs
  have hs:Integrable (fun x=>‖|g x|‖^2) μ:=continuous_unitCube_integrable (by fun_prop)
  have H:=normalizedMean_sq_le μ (by rw [hM];norm_num) hI hs
  simp only [normalizedMean,hM,inv_one,one_smul,one_mul,Real.norm_eq_abs,abs_abs,sq_abs] at H
  exact H

/-- Actual every-coefficient covariance test for finite dyadic Walsh
coefficients; this is the original Haar coefficient estimate with a different
orthonormal basis of the same finite step space. -/
theorem tensorCoeff_covariance {n N:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)
    {B:ℝ}(hB:0<B)
    (hCov:∀v:E,‖v‖=1→(∫x in unitCube n,(inner ℝ v (f x))^2)≤B⁻¹)
    (a:TensorBits n N):‖tensorCoeff (boxMean f) a‖^2≤B⁻¹:=by
  let c:=tensorCoeff (boxMean f) a
  by_cases hz:c=0
  · change ‖c‖^2≤_;rw [hz,norm_zero,zero_pow (by norm_num)];positivity
  let v: E:=‖c‖⁻¹ • c
  have hv:‖v‖=1:=norm_smul_inv_norm hz
  have hi:inner ℝ v c=‖c‖:=by
    rw [show v=‖c‖⁻¹ • c from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hz]
  have H:=tensorCoeff_inner_bound hf a v
  change |inner ℝ v c|≤_ at H
  rw [hi,abs_of_nonneg (norm_nonneg c)] at H
  have HS:=cube_abs_mean_square ((innerSL ℝ v).continuous.comp hf)
  change ‖c‖^2≤_
  exact ((pow_le_pow_left₀ (norm_nonneg _) H 2).trans HS).trans (hCov v hv)

end
end R529
