module

public import R450.GaussianNormalization

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

lemma uniformConst_rankOne_real:uniformConst ℝ 1=Real.pi/2:=by
  unfold uniformConst
  rw [gammaMean_real_one]
  norm_num
  rw [←pow_two,div_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]

lemma uniformConst_rankOne_complex:uniformConst ℂ 1=4/Real.pi:=by
  unfold uniformConst
  rw [gammaMean_complex_one]
  norm_num
  rw [←pow_two,div_pow,Real.sq_sqrt Real.pi_pos.le]
  field_simp [Real.pi_pos.ne']
  norm_num

lemma uniformConst_asymptotic (𝕜:Type*)[RCLike 𝕜]:
    Tendsto (fun r:ℕ=>uniformConst 𝕜 r/√(r:ℝ)) atTop (𝓝 ((gammaMean 𝕜 1)⁻¹)):=by
  have hB:=gammaMean_pos 𝕜 (by norm_num:0<1)
  have H: Tendsto (fun r:ℕ=>(gammaMean 𝕜 1*radialRatio 𝕜 r)⁻¹) atTop (𝓝 ((gammaMean 𝕜 1)⁻¹)):=by
    simpa using ((radialRatio_limit 𝕜).const_mul (gammaMean 𝕜 1)).inv₀ (by simpa using hB.ne')
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
  have hr':0<r:=by omega
  have hrR:0<(r:ℝ):=by exact_mod_cast hr'
  have hG:=gammaMean_pos 𝕜 hr'
  unfold uniformConst radialRatio
  field_simp [(Real.sqrt_pos.mpr hrR).ne',hB.ne',hG.ne']
  rw [Real.sq_sqrt hrR.le]

theorem real_asymptotic_constant:
    Tendsto (fun r:ℕ=>uniformConst ℝ r/√(r:ℝ)) atTop (𝓝 (√(Real.pi/2))) :=by
  have H:=uniformConst_asymptotic ℝ
  rw [gammaMean_real_one,←Real.sqrt_inv,inv_div] at H
  exact H

theorem complex_asymptotic_constant:
    Tendsto (fun r:ℕ=>uniformConst ℂ r/√(r:ℝ)) atTop (𝓝 (2/√Real.pi)):=by
  have H:=uniformConst_asymptotic ℂ
  rw [gammaMean_complex_one,inv_div] at H
  exact H

end
end R450
