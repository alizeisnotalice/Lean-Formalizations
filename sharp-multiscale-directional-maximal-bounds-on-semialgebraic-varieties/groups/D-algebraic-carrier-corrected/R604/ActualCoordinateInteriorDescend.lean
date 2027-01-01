module
public import R604.ActualSemiAlgebraicFiniteFiberBaseDimension
@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section

theorem actual_coordinate_projection_surjective {n k:ℕ}(e:Fin k↪Fin n):
    Function.Surjective (coordinateProjection e):=by
  intro y
  let x:Ambient n:=WithLp.toLp 2 (fun j=>if h:∃i:Fin k,e i=j then y (Classical.choose h) else 0)
  refine ⟨x,?_⟩
  ext i
  change (if h:∃l:Fin k,e l=e i then y (Classical.choose h) else 0)=y i
  have h:∃l:Fin k,e l=e i:=⟨i,rfl⟩
  rw [dif_pos h]
  rw [e.injective (Classical.choose_spec h)]

theorem actual_coordinate_projection_open {n k:ℕ}(e:Fin k↪Fin n):
    IsOpenMap (coordinateProjection e):=
  (cadFreeCoordinateCLM e).isOpenMap (actual_coordinate_projection_surjective e)

theorem actual_coordinate_interior_descend {n j k:ℕ}{S:Set (Ambient n)}
    (hkj:k≤j)(h:hasCoordinateInterior S j):hasCoordinateInterior S k:=by
  obtain ⟨e,hE⟩:=h
  let f:Fin k↪Fin j:=Fin.castLEEmb hkj
  refine ⟨f.trans e,?_⟩
  let U:=interior (coordinateProjection e '' S)
  have hU:(coordinateProjection f '' U).Nonempty:=hE.image _
  have hO:IsOpen (coordinateProjection f '' U):=actual_coordinate_projection_open f U isOpen_interior
  have hSub:coordinateProjection f '' U⊆coordinateProjection (f.trans e) '' S:=by
    rintro z ⟨u,hu,rfl⟩
    obtain ⟨x,hx,rfl⟩:=interior_subset hu
    exact ⟨x,hx,rfl⟩
  exact hU.mono (interior_maximal hSub hO)
end
end R604
