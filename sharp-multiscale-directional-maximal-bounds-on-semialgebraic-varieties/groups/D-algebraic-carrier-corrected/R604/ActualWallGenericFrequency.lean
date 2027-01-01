module
public import R604.ActualWallComponentGeometry
public import R604.ActualChainFrequency

@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_emptyInterior_dimension_pred {k:ℕ}(hk:0<k){Y:Set (Ambient k)}
    (hY:interior Y=∅):realDimensionLE Y (k-1):=by
  intro j hj
  rintro ⟨e,hInt⟩
  have hJK:j≤k:=by simpa using Fintype.card_le_of_injective e e.injective
  have he:j=k:=by omega
  subst j
  let E:Fin k≃Fin k:=Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
  let A:Ambient k≃ₗᵢ[ℝ] Ambient k:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ E.symm
  have hA:coordinateProjection e=A:=by
    funext x
    ext i
    change x (e i)=(A x) i
    simp [A,LinearIsometryEquiv.piLpCongrLeft_apply,E]
  rw [hA] at hInt
  have hInt' : interior (A '' Y)=A '' interior Y :=
    A.toHomeomorph.image_interior Y |>.symm
  rw [hInt',hY,image_empty] at hInt
  exact Set.not_nonempty_empty hInt

/-- Generic frequency avoids every column's zero on a common countable
dense net of the actual parameter domain. This directly forces the
finite union of scalar zero sets to have empty full-dimensional
interior; no analyticity or false uniform-in-frequency selection needed. -/
theorem actual_wall_generic_zero_dimension {k n d:ℕ}(hk:0<k)
    (S:Set (Ambient k))(X:Fin d→Ambient k→Ambient n)
    (hX:∀i,∀z∈S,X i z≠0):
    ∀ᵐξ:Ambient n∂volume,realDimensionLE {z∈S|∃i,⟪ξ,X i z⟫_ℝ=0} (k-1):=by
  obtain ⟨T,hTC,hTS,hST⟩:=TopologicalSpace.exists_countable_dense_subset S
  have hAE:∀ᵐξ:Ambient n∂volume,∀z∈T,∀i:Fin d,⟪ξ,X i z⟫_ℝ≠0:=by
    rw [ae_ball_iff hTC]
    intro z hz
    rw [ae_all_iff]
    intro i
    rw [ae_iff]; simpa only [not_not] using actual_hyperplane_null _ (hX i z (hTS hz))
  filter_upwards [hAE] with ξ hξ
  apply actual_emptyInterior_dimension_pred hk
  let Y:={z∈S|∃i,⟪ξ,X i z⟫_ℝ=0}
  change interior Y=∅
  by_contra h
  obtain ⟨z,hz⟩:=Set.nonempty_iff_ne_empty.mpr h
  have hZ:z∈S:=(interior_subset hz).1
  obtain ⟨w,hw⟩:=mem_closure_iff_nhds.mp (hST hZ) (interior Y) (isOpen_interior.mem_nhds hz)
  have hwY:w∈Y:=interior_subset hw.1
  obtain ⟨i,hi⟩:=hwY.2
  exact hξ w hw.2 i hi

end
end R604
