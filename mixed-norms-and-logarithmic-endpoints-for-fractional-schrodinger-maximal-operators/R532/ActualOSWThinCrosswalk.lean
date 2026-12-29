module
public import R532.ActualOSWGoodRows

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswPhysicalThin (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ):Prop:=
  ∀x∈oswBox,∀p u:ℂ,u≠0  →  ∀r>0,x∈oswPhysicalTube p u r  → 
    ν (oswSection G (oswPhysicalTube p u r) x) ≤ ENNReal.ofReal (K*r^s)

theorem oswScale_tendsto_zero : Tendsto (rwScale 2) atTop (𝓝 0):=by
  have he:∀n:ℕ,rwScale 2 n=((2:ℝ)⁻¹)^n:=by
    intro n
    simp only [rwScale,Nat.cast_ofNat,inv_pow]
  change Tendsto (fun n:ℕ=>rwScale 2 n) atTop (𝓝 0)
  simp_rw [he]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem oswDyadic_cover {r:ℝ}(hr:0<r)(hr1:r ≤ 1):
    ∃n:ℕ,r ≤ rwScale 2 n∧rwScale 2 n ≤ 2*r:=by
  obtain ⟨N,hN⟩:= (eventually_atTop.mp (oswScale_tendsto_zero.eventually (gt_mem_nhds hr)))
  obtain ⟨m,hm,hlo,hhi⟩:=rwActual_dyadic_cover N (hN N le_rfl).le hr1
  exact ⟨m,hlo,hhi⟩

/-- Exact actual physical line-tube thinness follows from chart
thinness for all dyadic scales, with the numerical dilation 4^s.
Every r>0 is included; the large-r case uses true probability mass. -/
theorem oswChartThin_to_physical (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (G:Set (ℂ × ℂ))(hG:G ⊆ oswBox ×ˢ oswBox){K s:ℝ}(hK:1 ≤ K)(hs:0 ≤ s)
    (hThin:oswChartThin ν G K s):
    oswPhysicalThin ν G (K*4^s) s:=by
  intro x hx p u hu r hr hxTube
  by_cases hr2:2*r ≤ 1
  · obtain ⟨v,a,b,ha,hb,hSub⟩:=oswPhysicalTube_chart_cover p u hu hr.le (by linarith) x hxTube hx
    obtain ⟨n,hn,hn'⟩:=oswDyadic_cover (show 0<2*r by positivity) hr2
    have hTube:oswPhysicalTube p u r ⊆ oswStrip v a b (rwScale 2 n):=
      hSub.trans (fun z hz=>hz.trans hn)
    have H:= hThin x hx n v a b ha hb (hTube hxTube)
    apply (measure_mono (oswSection_mono (Set.Subset.rfl) hTube x)).trans
    apply H.trans
    apply ENNReal.ofReal_le_ofReal
    have hPow:=Real.rpow_le_rpow (rwScale_pos (by norm_num) n).le (show rwScale 2 n ≤ 4*r by linarith only [hn']) hs
    calc
      _  ≤  K*(4*r)^s:=mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hK)
      _ = _:=by rw [Real.mul_rpow (by norm_num) hr.le];ring
  · have hR:1 ≤ 4*r:=by linarith only [lt_of_not_ge hr2]
    have hp:1 ≤ (4*r)^s:=by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hR hs
    have hK':1 ≤ K*4^s*r^s:=by
      rw [mul_assoc,←Real.mul_rpow (by norm_num) hr.le]
      exact (by simpa only [one_mul] using hp : (1:ℝ) ≤ 1*(4*r)^s).trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (by positivity) _))
    calc
      _  ≤  ν univ:=measure_mono (Set.subset_univ _)
      _ = 1:=measure_univ
      _  ≤  _:=by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK'

theorem oswPhysicalThin_to_chart (ν:Measure ℂ)
    (G:Set (ℂ × ℂ))(K s:ℝ)(hThin:oswPhysicalThin ν G K s):oswChartThin ν G K s:=by
  intro x hx n v a b ha hb hxS
  obtain ⟨p,u,hu,hCov⟩:=oswStrip_physicalTube_cover v a b (rwScale 2 n)
  exact (measure_mono (oswSection_mono (Set.Subset.rfl) hCov x)).trans
    (hThin x hx p u hu _ (rwScale_pos (by norm_num) n) (hCov hxS))

end
end R532
