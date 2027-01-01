module
public import Gap.Endpoint.PhaseAssembly
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter Endpoint
open scoped ENNReal Topology
theorem phase_nonnegative_telescope {Δ:Type*}(outer:Filter Δ)
    (P Q:ℕ→Δ→ℕ→ℝ≥0∞){A B q:ℝ≥0∞}
    (hq:q<1)(hB:B≠∞)
    (hstep:∀ j,∀ᶠ δ in outer,∀ᶠ k in atTop,P j δ k≤Q j δ k+P (j+1) δ k)
    (hQ:∀j,iteratedUpper outer (Q j)≤A*q^j)
    (hP:∀j,iteratedUpper outer (P j)≤B*q^j):
    iteratedUpper outer (P 0)≤A*(1-q)⁻¹:=by
  let U j:=iteratedUpper outer (P j)
  have hU(j:ℕ):U j≤A*q^j+U (j+1):=
    ((iteratedUpper_mono (hstep j)).trans (iteratedUpper_add_le _ _ _)).trans (add_le_add (hQ j) le_rfl)
  have hpartial(N:ℕ):U 0≤(∑ j∈Finset.range N,A*q^j)+U N:=by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact ih.trans (add_le_add_right (hU N) _)
  have hg(N:ℕ):∑ j∈Finset.range N,A*q^j≤A*(1-q)⁻¹:=by
    rw [←Finset.mul_sum,←ENNReal.tsum_geometric]
    gcongr
    exact sum_le_tsum (Finset.range N)
  have ht:Tendsto (fun N:ℕ=>A*(1-q)⁻¹+B*q^N) atTop (𝓝 (A*(1-q)⁻¹)):=by
    simpa only [mul_zero,add_zero] using
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hB))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun N=>(hpartial N).trans (add_le_add (hg N) (hP N))
end YauGap.Recovery
