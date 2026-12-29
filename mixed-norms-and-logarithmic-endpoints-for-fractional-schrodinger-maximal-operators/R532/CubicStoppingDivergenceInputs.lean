module
public import R532.CubicStoppingPhysicalTerminal

@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory FourierTransform
open scoped Topology Classical BigOperators SchwartzMap FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def cubicDivergenceExponents (j:ℕ):ℝ≥0∞:=if j=0 then 2 else ⊤

theorem cubicDivergenceExponents_ge (j:ℕ):1≤cubicDivergenceExponents j:=by unfold cubicDivergenceExponents;split<;>simp

def cubicDivergenceInputs (α γ κ:ℝ):GlideInputs:=
    glidePaperInputs cubicDivergenceExponents cubicDivergenceExponents_ge (α/6) 0 γ κ

theorem cubicDivergenceWeighted_eq (α γ κ:ℝ)(f:GlideSchwartz)(j:ℕ):
    ‖glideWeighted (cubicDivergenceInputs α γ κ) j f‖ =
      ‖(SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ) f).toLp (cubicDivergenceExponents j)‖:=rfl

theorem cubicSchwartz_scale_Lp (f:CubicSchwartz)(p:ℝ≥0∞)(hp:1≤p){d:ℝ}(hd:0≤d):
    ‖(((d:ℂ)•f):CubicSchwartz).toLp p‖=d*‖f.toLp p‖:=by
  letI:Fact (1≤p):=⟨hp⟩
  change ‖SchwartzMap.toLpCLM ℂ ℂ p volume ((d:ℂ)•f)‖=d*‖SchwartzMap.toLpCLM ℂ ℂ p volume f‖
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hd]

end
end R532
