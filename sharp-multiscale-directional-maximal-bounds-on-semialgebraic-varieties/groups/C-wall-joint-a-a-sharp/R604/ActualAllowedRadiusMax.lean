module
public import R604.ActualWallAlternativeContinuous
public import R604.ActualComparisonTelescope

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000

def allowedRadiusMax {α:Type*}{n s:ℕ}(E:Finset α)(U:α→Set (Fin s→ℝ))
    (R:α→(Fin s→ℝ)→Ambient n→ℂ)(x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r∈U z,ENNReal.ofReal ‖R z r x‖

theorem allowedRadius_sup_dense {s:ℕ}(U T:Set (Fin s→ℝ))(hTU:T⊆U)(hUT:U⊆closure T)
    (R:(Fin s→ℝ)→ℂ)(hR:Continuous R):
    (⨆r∈U,ENNReal.ofReal ‖R r‖)=⨆r∈T,ENNReal.ofReal ‖R r‖:=by
  let M:ℝ≥0∞:=⨆r∈T,ENNReal.ofReal ‖R r‖
  apply le_antisymm
  · apply iSup₂_le
    intro r hr
    by_contra! h
    let O: Set (Fin s→ℝ):={r|M<ENNReal.ofReal ‖R r‖}
    have hO:IsOpen O:=isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hR.norm)
    have hRO:r∈O:=h
    obtain ⟨v,hv⟩:=mem_closure_iff_nhds.mp (hUT hr) O (hO.mem_nhds hRO)
    have hV:ENNReal.ofReal ‖R v‖≤M:=le_iSup_of_le v (le_iSup_of_le hv.2 le_rfl)
    exact (not_lt_of_ge hV) hv.1
  · exact iSup₂_le fun r hr=>le_iSup_of_le r (le_iSup_of_le (hTU hr) le_rfl)

/-- A maximal function over an arbitrary allowable radius subset is
measurable up to null sets when using the actual continuous radius
representatives. The dense countable net is chosen within that same
allowable set, which need not contain rational points. -/
theorem allowedRadiusMax_aemeasurable {α:Type*}{n s:ℕ}(E:Finset α)(U:α→Set (Fin s→ℝ))
    (R:α→(Fin s→ℝ)→Ambient n→ℂ)
    (hR:∀z r,AEMeasurable (R z r) volume)
    (hC:∀ᵐx:Ambient n∂volume,∀z∈E,Continuous (fun r=>R z r x)):
    AEMeasurable (allowedRadiusMax E U R) volume:=by
  choose T hTC hTU hUT using fun z=>TopologicalSpace.exists_countable_dense_subset (U z)
  let M:=allowedRadiusMax E T R
  have hM:AEMeasurable M volume:=by
    unfold M allowedRadiusMax
    apply AEMeasurable.biSup (E:Set α) E.finite_toSet.countable
    intro z hz
    apply AEMeasurable.biSup (T z) (hTC z)
    intro r hr
    exact (hR z r).norm.ennreal_ofReal
  apply hM.congr
  filter_upwards [hC] with x hx
  unfold M allowedRadiusMax
  congr 1
  funext z
  congr 1
  funext hz
  exact (allowedRadius_sup_dense (U z) (T z) (hTU z) (hUT z) _ (hx z hz)).symm

end
end R604
