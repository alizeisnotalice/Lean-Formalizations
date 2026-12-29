module
public import R532.ActualBilinearSimpleBound
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section
namespace R532.Bilinear
open Complex Set Filter MeasureTheory Finset
open scoped Topology Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)

def bilinearSimpleApprox (f:BilinearL2 μ)(n:ℕ):SimpleFunc Ω ℂ:=
  SimpleFunc.approxOn f (Lp.stronglyMeasurable f).measurable (range (f:Ω→ℂ)∪{0}) 0 (by simp) n

theorem bilinearSimpleApprox_memLp (f:BilinearL2 μ){q:ℝ≥0∞}(hf:MemLp f q μ)(n:ℕ):
    MemLp (bilinearSimpleApprox μ f n) q μ:=
  SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable f).measurable hf n

theorem bilinearSimpleApprox_tendsto (f:BilinearL2 μ){q:ℝ≥0∞}[Fact (1≤q)](hq:q≠⊤)
    (hf:MemLp f q μ):
    Tendsto (fun n=>(bilinearSimpleApprox_memLp μ f hf n).toLp (bilinearSimpleApprox μ f n))
      atTop (𝓝 (hf.toLp (f:Ω→ℂ))):=
  SimpleFunc.tendsto_approxOn_range_Lp hq (Lp.stronglyMeasurable f).measurable hf

theorem bilinearSimpleApprox_tendsto_two (f:BilinearL2 μ):
    Tendsto (fun n=>(bilinearSimpleApprox_memLp μ f (Lp.memLp f) n).toLp (bilinearSimpleApprox μ f n))
      atTop (𝓝 f):=by
  simpa only [Lp.toLp_coeFn] using
    bilinearSimpleApprox_tendsto μ f (q:=2) (by norm_num) (Lp.memLp f)

theorem bilinearSimpleApprox_tendsto_integral (f:BilinearL2 μ){p:ℝ}(hp:1≤p)
    (hf:MemLp f (ENNReal.ofReal p) μ):
    Tendsto (fun n=>(∫x,‖bilinearSimpleApprox μ f n x‖^p ∂μ)^(1/p))
      atTop (𝓝 ((∫x,‖f x‖^p ∂μ)^(1/p))):=by
  letI : Fact (1≤ENNReal.ofReal p):=⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have H:=(bilinearSimpleApprox_tendsto μ f (by simp) hf).norm
  simp_rw [bilinear_lp_norm μ (by linarith:0<p)] at H
  exact H

theorem bilinear_tendsto (B:BilinearForm μ)(A:ℝ)
    (h₂:∀f g,‖B f g‖≤A*‖f‖*‖g‖)
    {f g:BilinearL2 μ}{F G:ℕ→BilinearL2 μ}(hf:Tendsto F atTop (𝓝 f))(hg:Tendsto G atTop (𝓝 g)):
    Tendsto (fun n=>B (F n) (G n)) atTop (𝓝 (B f g)):=by
  let T:=B.mkContinuous₂ A h₂
  exact (T.continuous₂.tendsto (f,g)).comp (hf.prodMk_nhds hg)

end
end R532.Bilinear
