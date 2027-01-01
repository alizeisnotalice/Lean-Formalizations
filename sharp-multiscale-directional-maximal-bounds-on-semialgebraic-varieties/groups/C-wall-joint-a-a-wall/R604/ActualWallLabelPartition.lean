module
public import R604.ActualWallCurveInputPartition

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- The original allowable radii are unchanged when splitting labels
on the wall and inside its complement. In particular this works for
arbitrary radius restrictions, even non-Borel radius subsets. -/
theorem actual_wall_allowed_partition {α:Type*}{n s:ℕ}(E:Finset α)
    (wall:α→Prop)(U:α→Set (Fin s→ℝ))
    (A:α→(Fin s→ℝ)→Ambient n→ℂ)
    (hA:∀z r,AEMeasurable (A z r) volume)
    (hCont:∀ᵐx:Ambient n∂volume,∀z∈E,Continuous (fun r=>A z r x)):
    ennL2Size volume (allowedRadiusMax E U A)≤
      ennL2Size volume (allowedRadiusMax (E.filter wall) U A)+
      ennL2Size volume (allowedRadiusMax (E.filter fun z=>¬wall z) U A):=by
  let E₁:=E.filter wall
  let E₂:=E.filter fun z=>¬wall z
  have hM : allowedRadiusMax E U A ≤ fun x=>allowedRadiusMax E₁ U A x+allowedRadiusMax E₂ U A x:=by
    intro x
    unfold allowedRadiusMax
    refine iSup₂_le fun z hz=>iSup₂_le fun r hr=>?_
    by_cases hzW:wall z
    · have hh:ENNReal.ofReal ‖A z r x‖≤allowedRadiusMax E₁ U A x:=by
        unfold allowedRadiusMax
        exact le_iSup_of_le z (le_iSup_of_le (Finset.mem_filter.mpr ⟨hz,hzW⟩)
          (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
      exact hh.trans le_self_add
    · have hh:ENNReal.ofReal ‖A z r x‖≤allowedRadiusMax E₂ U A x:=by
        unfold allowedRadiusMax
        exact le_iSup_of_le z (le_iSup_of_le (Finset.mem_filter.mpr ⟨hz,hzW⟩)
          (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
      exact hh.trans le_add_self
  apply (ennL2Size_mono_ae (Filter.Eventually.of_forall hM)).trans
  exact ennL2Size_add volume
    (allowedRadiusMax_aemeasurable E₁ U A hA (hCont.mono fun x hx z hz=>hx z (Finset.mem_filter.mp hz).1))
    (allowedRadiusMax_aemeasurable E₂ U A hA (hCont.mono fun x hx z hz=>hx z (Finset.mem_filter.mp hz).1))

end
end R604
