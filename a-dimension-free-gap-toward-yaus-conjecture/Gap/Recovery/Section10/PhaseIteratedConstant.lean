module
public import Gap.Recovery.Section10.PhaseNonnegativeDyadic
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter Endpoint
open scoped ENNReal Topology
theorem phase_iteratedUpper_le_constant {Δ:Type*}(outer:Filter Δ)[NeBot outer]
    (F:Δ→ℕ→ℝ≥0∞)(c:ℝ≥0∞)
    (h:∀ᶠ δ in outer,∀ᶠ k in atTop,F δ k≤c):
    iteratedUpper outer F≤c:=by
  have hB:=iteratedUpper_mono (f:=F) (g:=fun _ _=>c) h
  simpa only [iteratedUpper,limsup_const] using hB

theorem phase_iteratedUpper_remove_error {Δ:Type*}(outer:Filter Δ)[NeBot outer]
    (F:Δ→ℕ→ℝ≥0∞)(g:ℝ→ℝ≥0∞)(c:ℝ≥0∞)
    (h:∀ η>0,∀ᶠ δ in outer,∀ᶠ k in atTop,F δ k≤g η)
    (hG:Tendsto g (𝓝[Ioi (0:ℝ)] 0) (𝓝 c)):
    iteratedUpper outer F≤c:=by
  have hBound:∀ᶠ η in 𝓝[Ioi (0:ℝ)] 0,iteratedUpper outer F≤g η:=by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact phase_iteratedUpper_le_constant outer F (g η) (h η hη)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hG hBound
end YauGap.Recovery
