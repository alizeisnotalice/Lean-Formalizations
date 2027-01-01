module
public import Gap.Recovery.Section10.ActualRetainedPsiHeat
public import Gap.Endpoint.LocalAmplitudeHeat
public import Gap.Endpoint.PositivePrimitiveAlgebra

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Dimension-free amplitude multiplier preparation from the literal
physical cutoff. Both the amplitude equation and the local bound are
kept, and the physical heat estimate of the true cutoff is consumed. -/
theorem actual_psi_amplitude_heat {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s:ℝ}{ι:Type*}
    (Q:CommonPhysicalSources hn p pair s ι)
    {c C T t K H level:ℝ}(R:Transport.Range Q c C T)(ht:t∈Ioc 0 T)
    (hK:0≤K)(hH:0≤H)(hLevel:0<level)
    {f g:Amb n→ℝ}(hf:ContDiff ℝ ∞ f)
    (hEq:∀ᵐy∂round n,s*lapS f y= -(ρ y*g y))
    (w:PhysicalCutoff n)(hSupport:∀ᵐy∂round n,w.value y≠0→
       y∈centralBand c C s Q.scale t∧level≤Q.weight y)
    (hBound:∀ᵐy∂round n,w.value y≠0→|f y|+|g y|≤K)
    (hHeat:∀x,‖x‖=Real.sqrt n→positiveHeatPrimitive n t w.derivativeSource x≤ENNReal.ofReal H):
    ∀x,‖x‖=Real.sqrt n→positiveHeatPrimitive n t (fun y=>(w.value y)^2*‖gradS f y‖^2) x≤
      ENNReal.ofReal ((2*(K+3))^2+(4*(2*(K+3))*K/level)*massConstant C+(2*(K+3))^2*(14*H)):=by
  have hD:Integrable (fun y=>2*|w.laplacian y|+14*‖w.gradient y‖^2) (round n):=
    (w.weak.integrable.abs.const_mul 2).add ((w.weak.jet.2.1.integrable_norm_pow (p:=2) (by norm_num)).const_mul 14)
  have hD₀:∀ᵐy∂round n, (fun y=>2*|w.laplacian y|+14*‖w.gradient y‖^2) y≤(14:ℝ) • w.derivativeSource y:=by
    filter_upwards with y
    change 2*|w.laplacian y|+14*‖w.gradient y‖^2≤14*(|w.laplacian y|+‖w.gradient y‖^2)
    linarith only [abs_nonneg (w.laplacian y)]
  have hCut:∀x,‖x‖=Real.sqrt n→positiveHeatPrimitive n t (fun y=>2*|w.laplacian y|+14*‖w.gradient y‖^2) x≤ENNReal.ofReal (14*H):=by
    intro x hx
    apply (positiveHeatPrimitive_mono_source hn hx hD (w.derivativeSource_integrable.const_mul 14) hD₀).trans
    change positiveHeatPrimitive n t ((14:ℝ) • w.derivativeSource) x ≤ _
    rw [positiveHeatPrimitive_smul n (by norm_num: (0:ℝ)≤14),ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤14)]
    exact mul_le_mul' le_rfl (hHeat x hx)
  exact common_local_amplitude_heat_budget Q R ht hK (mul_nonneg (by norm_num) hH) hLevel hf hEq w.weak w.nonnegative hSupport hBound hCut

end YauGap.Recovery
