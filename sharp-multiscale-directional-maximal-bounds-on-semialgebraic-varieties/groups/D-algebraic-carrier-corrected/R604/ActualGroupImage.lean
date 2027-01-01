module
public import R604.ActualSamplingNormExpectation

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- Coincident base labels with the same comparison vector tuple do not
increase the actual maximal operator: all radii remain independently free. -/
theorem actual_group_image_eq {m n s:ℕ}{α:Type*}(E:Finset α)
    (y:α→Ambient m)(V:α→Fin s→Ambient n)(W:Ambient m→Fin s→Ambient n)
    (h:∀z∈E,W (y z)=V z):
    groupMaximal E V=groupMaximal (E.image y) W:=by
  funext f x
  unfold groupMaximal
  apply le_antisymm
  · refine iSup_le (fun z=>iSup_le (fun hz=>?_))
    rw [←h z hz]
    exact le_iSup_of_le (y z) (le_iSup_of_le (Finset.mem_image.mpr ⟨z,hz,rfl⟩) le_rfl)
  · refine iSup_le (fun u=>iSup_le (fun hu=>?_))
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    rw [h z hz]
    exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)

end
end R604
