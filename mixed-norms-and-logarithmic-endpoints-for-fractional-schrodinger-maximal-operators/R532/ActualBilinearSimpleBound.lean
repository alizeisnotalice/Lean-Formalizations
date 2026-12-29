module
public import R532.ActualBilinearAnalytic

@[expose] public section
namespace R532.Bilinear
open Complex Set Filter MeasureTheory Finset Complex.HadamardThreeLines
open scoped Topology Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)

theorem bilinear_rpow_balance {p θ:ℝ}(hp:0<p)(hθ:0≤θ∧θ≤1)
    (hP:p*((1-θ)/2+θ/3)=1){x:ℝ}(hx:0≤x):
    (x^(1/2:ℝ))^(1-θ)*(x^(1/3:ℝ))^θ=x^(1/p):=by
  have H: (1/2:ℝ)*(1-θ)+(1/3:ℝ)*θ=1/p:=by
    apply (eq_div_iff hp.ne').2
    linarith only [hP, show p*((1-θ)/2+θ/3)=((1/2:ℝ)*(1-θ)+(1/3:ℝ)*θ)*p by ring]
  rw [←Real.rpow_mul hx,←Real.rpow_mul hx,←Real.rpow_add' hx (by rw [H]; positivity),H]

theorem bilinear_scalar_balance {p θ A C x y:ℝ}(hp:0<p)(hθ:0≤θ∧θ≤1)
    (hP:p*((1-θ)/2+θ/3)=1)(hA:0≤A)(hC:0≤C)(hx:0≤x)(hy:0≤y):
    (A*x^(1/2:ℝ)*y^(1/2:ℝ))^(1-θ)*(C*x^(1/3:ℝ)*y^(1/3:ℝ))^θ=
      A^(1-θ)*C^θ*x^(1/p)*y^(1/p):=by
  rw [Real.mul_rpow (by positivity:0≤A*x^(1/2:ℝ)) (by positivity:0≤y^(1/2:ℝ)),
    Real.mul_rpow hA (by positivity:0≤x^(1/2:ℝ)),
    Real.mul_rpow (by positivity:0≤C*x^(1/3:ℝ)) (by positivity:0≤y^(1/3:ℝ)),
    Real.mul_rpow hC (by positivity:0≤x^(1/3:ℝ)),
    ←bilinear_rpow_balance hp hθ hP hx,←bilinear_rpow_balance hp hθ hP hy]
  ring

theorem bilinear_interpolate_simple (B:BilinearForm μ){A C:ℝ}(hA:0≤A)(hC:0≤C)
    (h₂:∀f g,‖B f g‖≤A*‖f‖*‖g‖)
    (h₃:∀f g:BilinearL2 μ,MemLp f 3 μ→MemLp g 3 μ→
        ‖B f g‖≤C*(∫x,‖f x‖^(3:ℝ) ∂μ)^(1/3:ℝ)*(∫x,‖g x‖^(3:ℝ) ∂μ)^(1/3:ℝ))
    {p θ:ℝ}(hp:0<p)(hθ:0≤θ∧θ≤1)(hP:p*((1-θ)/2+θ/3)=1)
    (f g:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    ‖B (hf.toLp f) (hg.toLp g)‖≤A^(1-θ)*C^θ*
      (∫x,‖f x‖^p ∂μ)^(1/p)*(∫x,‖g x‖^p ∂μ)^(1/p):=by
  let F:=interpBilinearPath μ B f g hf hg p
  let x:=∫t,‖f t‖^p ∂μ
  let y:=∫t,‖g t‖^p ∂μ
  have hx:0≤x:=integral_nonneg fun _=>by positivity
  have hy:0≤y:=integral_nonneg fun _=>by positivity
  have hleft:∀z∈Complex.re ⁻¹' {(0:ℝ)},‖F z‖≤A*x^(1/2:ℝ)*y^(1/2:ℝ):=by
    intro z hz
    have hz':z.re=0:=hz
    change ‖B (interpSimplePath μ f hf p z) (interpSimplePath μ g hg p z)‖≤_
    refine (h₂ _ _).trans_eq ?_
    rw [interpSimplePath_boundary2 μ f hf hp z hz',interpSimplePath_boundary2 μ g hg hp z hz']
  have hright:∀z∈Complex.re ⁻¹' {(1:ℝ)},‖F z‖≤C*x^(1/3:ℝ)*y^(1/3:ℝ):=by
    intro z hz
    have hz':z.re=1:=hz
    change ‖B (interpSimplePath μ f hf p z) (interpSimplePath μ g hg p z)‖≤_
    refine (h₃ _ _ (interpSimplePath_memLp μ f hf p z 3 (by norm_num)) (interpSimplePath_memLp μ g hg p z 3 (by norm_num))).trans_eq ?_
    rw [interpSimplePath_boundary3 μ f hf hp z hz',interpSimplePath_boundary3 μ g hg hp z hz']
  have hstrip:(θ:ℂ)∈verticalClosedStrip 0 1:=by
    change 0≤(θ:ℂ).re∧(θ:ℂ).re≤1
    simpa using hθ
  have H:=norm_le_interp_of_mem_verticalClosedStrip' (f:=F) (z:=(θ:ℂ)) (by norm_num) hstrip
    (interpBilinearPath_differentiable μ B f g hf hg p).diffContOnCl
    (interpBilinearPath_bdd μ B A hA h₂ f g hf hg hp) hleft hright
  simp only [Complex.ofReal_re,sub_zero,sub_zero,div_one] at H
  rw [bilinear_scalar_balance hp hθ hP hA hC hx hy] at H
  change ‖B (interpSimplePath μ f hf p θ) (interpSimplePath μ g hg p θ)‖≤_ at H
  rw [interpSimplePath_theta μ f hf hp hθ hP,interpSimplePath_theta μ g hg hp hθ hP] at H
  exact H

end
end R532.Bilinear
