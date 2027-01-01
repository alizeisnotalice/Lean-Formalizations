module
public import R604.ActualSemiAlgebraicFiniteFiberBaseDimension
public import R604.ActualPlaneGraphChart

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

/-- The fixed selected coordinates of a direction from a graph
chart leave precisely n−d independent free coordinates. This
works for every fixed input vector, including the zero vector. -/
theorem actual_plane_affine_fiber_dimension {n d:ℕ}(e:Fin d↪Fin n)(v:Ambient d):
    realDimensionLE {x:Ambient n|coordinateProjection e x=v} (n-d):=by
  let T:Type:=↥((Set.range e)ᶜ:Set (Fin n))
  letI:Fintype T:=Fintype.ofFinite T
  let F:EuclideanSpace ℝ T→Ambient n:=fun w=>WithLp.toLp 2 (fun j=>
    if h:j∈Set.range e then v (Classical.choose h) else w ⟨j,h⟩)
  have hF:Differentiable ℝ F:=by
    apply (WithLp.linearEquiv 2 ℝ (Fin n→ℝ)).symm.toLinearMap.toContinuousLinearMap.differentiable.comp
    apply differentiable_pi.mpr
    intro j
    by_cases hj:j∈Set.range e
    · simp only [dif_pos hj];exact differentiable_const _
    · simp only [dif_neg hj]
      exact (ContinuousLinearMap.proj ⟨j,hj⟩).differentiable.comp
        ((WithLp.linearEquiv 2 ℝ (T→ℝ)).toLinearMap.toContinuousLinearMap.differentiable)
  have hSub:{x:Ambient n|coordinateProjection e x=v}⊆F '' Set.univ:=by
    intro x hx
    let w:EuclideanSpace ℝ T:=WithLp.toLp 2 (fun j=>x j.val)
    refine ⟨w,Set.mem_univ _,?_⟩
    ext j
    change (if h:j∈Set.range e then v (Classical.choose h) else w ⟨j,h⟩)=x j
    by_cases hj:j∈Set.range e
    · rw [dif_pos hj]
      have H:coordinateProjection e x=v:=hx
      have HH:=congrArg (fun z:Ambient d=>z (Classical.choose hj)) H
      change x (e (Classical.choose hj))=v (Classical.choose hj) at HH
      rw [Classical.choose_spec hj] at HH
      exact HH.symm
    · rw [dif_neg hj]
  apply realDimensionLE_of_dimH_le
  apply (dimH_mono hSub).trans (hF.differentiableOn.dimH_image_le.trans ?_)
  have hT:Fintype.card T=n-d:=by
    change Fintype.card (↥((Set.range e)ᶜ:Set (Fin n)))=_
    rw [Fintype.card_compl_set,Set.card_range_of_injective e.injective]
    simp
  have hRank:Module.finrank ℝ (EuclideanSpace ℝ T)=Fintype.card T:=by
    rw [(WithLp.linearEquiv 2 ℝ (T→ℝ)).finrank_eq,Module.finrank_pi]
  rw [Real.dimH_univ_eq_finrank,hRank,hT]

end
end R604
