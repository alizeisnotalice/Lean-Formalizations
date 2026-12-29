module
public import R532.ActualBilinearNorm

@[expose] public section
namespace R532.Bilinear
open Complex Set Filter MeasureTheory Finset
open scoped Topology Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)

abbrev BilinearForm:=BilinearL2 μ →ₗ[ℂ] BilinearL2 μ →ₗ[ℂ] ℂ

def interpBilinearPath (B:BilinearForm μ)(f g:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(hg:MemLp g 2 μ)
    (p:ℝ)(z:ℂ):ℂ:=B (interpSimplePath μ f hf p z) (interpSimplePath μ g hg p z)

theorem interpBilinearPath_sum (B:BilinearForm μ)(f g:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(hg:MemLp g 2 μ)
    (p:ℝ)(z:ℂ):
    interpBilinearPath μ B f g hf hg p z=
      ∑a∈f.range,∑b∈g.range,interpCoeff p a z*interpCoeff p b z*
        B (interpSimpleBasis μ f hf a) (interpSimpleBasis μ g hg b):=by
  simp only [interpBilinearPath,interpSimplePath_sum,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem interpBilinearPath_differentiable (B:BilinearForm μ)(f g:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(hg:MemLp g 2 μ)(p:ℝ):
    Differentiable ℂ (interpBilinearPath μ B f g hf hg p):=by
  have hfun:interpBilinearPath μ B f g hf hg p = (fun z=>∑a∈f.range,∑b∈g.range,
      interpCoeff p a z*interpCoeff p b z*B (interpSimpleBasis μ f hf a) (interpSimpleBasis μ g hg b)) :=
    funext (interpBilinearPath_sum μ B f g hf hg p)
  rw [hfun]
  apply Differentiable.fun_sum
  intro a ha
  apply Differentiable.fun_sum
  intro b hb
  exact ((interpCoeff_differentiable p a).mul (interpCoeff_differentiable p b)).mul (differentiable_const _)

theorem interpSimplePath_bounded (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ){p:ℝ}(hp:0<p)
    (z:ℂ)(hz:0≤z.re∧z.re≤1):
    ‖interpSimplePath μ f hf p z‖≤∑a∈f.range,max 1 (‖a‖^p)*‖interpSimpleBasis μ f hf a‖:=by
  rw [interpSimplePath_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (interpCoeff_strip_bound hp a z hz) (norm_nonneg _)

theorem interpBilinearPath_bdd (B:BilinearForm μ)(A:ℝ)(hA:0≤A)
    (h₂:∀f g,‖B f g‖≤A*‖f‖*‖g‖)(f g:SimpleFunc Ω ℂ)
    (hf:MemLp f 2 μ)(hg:MemLp g 2 μ){p:ℝ}(hp:0<p):
    BddAbove ((norm ∘ interpBilinearPath μ B f g hf hg p) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1):=by
  refine ⟨A*(∑a∈f.range,max 1 (‖a‖^p)*‖interpSimpleBasis μ f hf a‖)*
      (∑b∈g.range,max 1 (‖b‖^p)*‖interpSimpleBasis μ g hg b‖),?_⟩
  rintro y ⟨z,hz,rfl⟩
  change 0≤z.re ∧ z.re≤1 at hz
  change ‖B (interpSimplePath μ f hf p z) (interpSimplePath μ g hg p z)‖≤_
  refine (h₂ _ _).trans ?_
  gcongr
  · exact interpSimplePath_bounded μ f hf hp z hz
  · exact interpSimplePath_bounded μ g hg hp z hz

end
end R532.Bilinear
