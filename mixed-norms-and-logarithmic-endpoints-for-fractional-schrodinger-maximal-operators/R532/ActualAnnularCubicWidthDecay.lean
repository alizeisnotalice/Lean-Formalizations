module
public import R532.ActualAnnularCubicGeometry

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical Topology
noncomputable section

theorem cubic_width_absorb (β ζ ε C:ℝ)(hβ:0<β)(hζ:0<ζ)(hε:0<ε)(hζε:ζ≤ε/10000)(hC:0<C):
    ∃M≥1,∀m≥M,∀S:Finset ℕ,(∀j∈S,(m^4)^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤(m^4)^(-β))→
      C*(∑j∈S,(annularFreqWidth j)^(-ζ)*(cubicScale m (annularFreqWidth j))^(2*ε))≤1/2:=by
  have hpos:0<2*ε-ζ:=by linarith
  have h1:Tendsto (fun m:ℝ=>m^(-4*β*(2*ε-ζ))) atTop (𝓝 0):=by
    have H:=tendsto_rpow_neg_atTop (show 0<4*β*(2*ε-ζ) by positivity)
    convert H using 1 <;> ring
  have h2:Tendsto (fun m:ℝ=>m^(400*ζ-ε/2)) atTop (𝓝 0):=by
    have H:=tendsto_rpow_neg_atTop (show 0<ε/2-400*ζ by linarith)
    convert H using 1 <;> ring
  have h:=((h1.div_const (1-(2:ℝ)^(-(2*ε-ζ)))).add (h2.div_const (1-(2:ℝ)^(-ζ)))).const_mul
    (C*(2:ℝ)^(2*ε))
  have h':Tendsto (fun m:ℝ=>C*((2:ℝ)^(2*ε)*
        (m^(-4*β*(2*ε-ζ))/(1-(2:ℝ)^(-(2*ε-ζ)))+m^(400*ζ-ε/2)/(1-(2:ℝ)^(-ζ))))) atTop (𝓝 0):=by
    simpa [mul_assoc] using h
  obtain ⟨M,hM⟩:=eventually_atTop.mp (h'.eventually (gt_mem_nhds (by norm_num:0<(1/2:ℝ))))
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro m hm S hS
  exact (mul_le_mul_of_nonneg_left (cubic_width_sum S m β ζ ε ((le_max_left _ _).trans hm) hβ hζ hε hζε hS) hC.le).trans
    (hM m ((le_max_right _ _).trans hm)).le

end
end R532
