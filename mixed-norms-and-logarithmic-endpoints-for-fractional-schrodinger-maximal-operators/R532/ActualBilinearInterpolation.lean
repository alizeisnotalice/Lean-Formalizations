module
public import R532.ActualBilinearDensity

@[expose] public section
namespace R532.Bilinear
open Complex Set Filter MeasureTheory Finset
open scoped Topology Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)

/-- Exact complex scalar bilinear interpolation between the two diagonal
exponents 2 and 3. All inputs are genuine classes in L², with finite indicated
moment. The two endpoint estimates are the only operator hypotheses. -/
theorem bilinear_interpolate (B:BilinearForm μ){A C:ℝ}(hA:0≤A)(hC:0≤C)
    (h₂:∀f g,‖B f g‖≤A*‖f‖*‖g‖)
    (h₃:∀f g:BilinearL2 μ,MemLp f 3 μ→MemLp g 3 μ→
        ‖B f g‖≤C*(∫x,‖f x‖^(3:ℝ) ∂μ)^(1/3:ℝ)*(∫x,‖g x‖^(3:ℝ) ∂μ)^(1/3:ℝ))
    {p θ:ℝ}(hθ:0≤θ∧θ≤1)(hp:1≤p)(hP:p*((1-θ)/2+θ/3)=1)
    (f g:BilinearL2 μ)(hf:MemLp f (ENNReal.ofReal p) μ)(hg:MemLp g (ENNReal.ofReal p) μ):
    ‖B f g‖≤A^(1-θ)*C^θ*
      (∫x,‖f x‖^p ∂μ)^(1/p)*(∫x,‖g x‖^p ∂μ)^(1/p):=by
  have hp0:0<p:=by linarith
  have h1:=
    (bilinear_tendsto μ B A h₂ (bilinearSimpleApprox_tendsto_two μ f) (bilinearSimpleApprox_tendsto_two μ g)).norm
  have hK:Tendsto (fun _:ℕ=>A^(1-θ)*C^θ) atTop (𝓝 (A^(1-θ)*C^θ)):=tendsto_const_nhds
  have h2:=(hK.mul (bilinearSimpleApprox_tendsto_integral μ f hp hf)).mul
    (bilinearSimpleApprox_tendsto_integral μ g hp hg)
  refine le_of_tendsto_of_tendsto' h1 h2 ?_
  intro n
  exact bilinear_interpolate_simple μ B hA hC h₂ h₃ hp0 hθ hP
    (bilinearSimpleApprox μ f n) (bilinearSimpleApprox μ g n)
    (bilinearSimpleApprox_memLp μ f (Lp.memLp f) n) (bilinearSimpleApprox_memLp μ g (Lp.memLp g) n)

/-- Natural powers at the upper endpoint, as used by the physical bilinear
annular operator. The interpolation parameter is 6(1/2 - 1/p). -/
theorem bilinear_interpolate_p (B:BilinearForm μ){A C:ℝ}(hA:0≤A)(hC:0≤C)
    (h₂:∀f g,‖B f g‖≤A*‖f‖*‖g‖)
    (h₃:∀f g:BilinearL2 μ,MemLp f 3 μ→MemLp g 3 μ→
        ‖B f g‖≤C*(∫x,‖f x‖^3 ∂μ)^(1/3:ℝ)*(∫x,‖g x‖^3 ∂μ)^(1/3:ℝ))
    {p:ℝ}(hp:2≤p)(hp3:p≤3)
    (f g:BilinearL2 μ)(hf:MemLp f (ENNReal.ofReal p) μ)(hg:MemLp g (ENNReal.ofReal p) μ):
    ‖B f g‖≤A^(6/p-2)*C^(3-6/p)*
      (∫x,‖f x‖^p ∂μ)^(1/p)*(∫x,‖g x‖^p ∂μ)^(1/p):=by
  have hp0:0<p:=by linarith
  have hdivlo:2≤6/p:=(le_div_iff₀ hp0).2 (by linarith)
  have hdivhi:6/p≤3:=(div_le_iff₀ hp0).2 (by linarith)
  have hθ:0≤3-6/p ∧ 3-6/p≤1:=by constructor <;> linarith
  have hP:p*((1-(3-6/p))/2+(3-6/p)/3)=1:=by field_simp <;> ring
  have H:=bilinear_interpolate μ B hA hC h₂ (by
      intro f g hfm hgm
      simpa only [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] using h₃ f g hfm hgm)
    hθ (by linarith:1≤p) hP f g hf hg
  rw [show 1-(3-6/p)=6/p-2 by ring] at H
  exact H

end
end R532.Bilinear
