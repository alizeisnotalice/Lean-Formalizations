module
public import R604.ActualPlaneFrameGroupCarrier
public import R604.ActualFormalKernelMajorant
public import R604.ActualPlaneSlice

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped ENNReal Classical InnerProductSpace
noncomputable section

theorem actualPlaneFrameLinear_norm {n d:ℕ}(v:Fin d→Ambient n)(hv:Orthonormal ℝ v)(t:Ambient d):
    ‖formalLinear v t‖=‖t‖:=by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),formalLinear_apply,←real_inner_self_eq_norm_sq]
  rw [hv.inner_sum (fun i=>t i) (fun i=>t i) Finset.univ,EuclideanSpace.real_norm_sq_eq]
  simp [pow_two]

def actualPlaneFrameLinearIsometry {n d:ℕ}(v:Fin d→Ambient n)(hv:Orthonormal ℝ v):
    Ambient d→ₗᵢ[ℝ] Ambient n:=
  ⟨(formalLinear v).toLinearMap,actualPlaneFrameLinear_norm v hv⟩

theorem actualPlaneFrameLinear_range {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (v:Fin d→Ambient n)(hv:Orthonormal ℝ v)(hV:∀i,v i∈planeRange P):
    Set.range (formalLinear v)=planeRange P:=by
  let A:=actualPlaneFrameLinearIsometry v hv
  have hRange:(formalLinear v).toLinearMap.range≤planeSubspace P:=by
    rintro x ⟨t,rfl⟩
    change formalLinear v t∈planeSubspace P
    rw [formalLinear_apply]
    apply Submodule.sum_mem
    intro i _
    have H:=hV i
    rw [planeRange_eq_subspace P hP] at H
    exact Submodule.smul_mem _ _ H
  have hRank:Module.finrank ℝ (formalLinear v).toLinearMap.range=d:=by
    change Module.finrank ℝ A.toLinearMap.range=d
    rw [LinearMap.finrank_range_of_inj A.injective,ambient_finrank]
  have hEq:(formalLinear v).toLinearMap.range=planeSubspace P:=
    Submodule.eq_of_le_of_finrank_le hRange (by rw [hRank,planeSubspace_finrank P hP])
  rw [planeRange_eq_subspace P hP,←hEq]
  rfl

theorem actualPlaneFrameLinear_measure {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (v:Fin d→Ambient n)(hv:Orthonormal ℝ v)(hV:∀i,v i∈planeRange P):
    Measure.map (formalLinear v) (volume:Measure (Ambient d))=
      (Measure.euclideanHausdorffMeasure d).restrict (planeRange P):=by
  have hI:Isometry (formalLinear v):=(actualPlaneFrameLinearIsometry v hv).isometry
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,hI.map_euclideanHausdorffMeasure,
    actualPlaneFrameLinear_range P hP v hv hV]

/-- The genuine Hausdorff ball-average agrees with any selected
orthonormal frame on the exact same original plane. -/
theorem actualPlaneAverage_arbitrary_frame {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (v:Fin d→Ambient n)(hv:Orthonormal ℝ v)(hV:∀i,v i∈planeRange P)
    (R:ℝ)(f:Ambient n→ℂ)(x:Ambient n):
    planeAverage d P R f x=(R^d)⁻¹*∫t in ball (0:Ambient d) R,‖f (x-formalLinear v t)‖:=by
  unfold planeAverage
  rw [inter_comm (planeRange P),←Measure.restrict_restrict measurableSet_ball,←actualPlaneFrameLinear_measure P hP v hv hV]
  have hI:Isometry (formalLinear v):=(actualPlaneFrameLinearIsometry v hv).isometry
  rw [hI.isClosedEmbedding.setIntegral_map]
  have H:formalLinear v ⁻¹' ball (0:Ambient n) R=ball (0:Ambient d) R:=by
    ext t
    change dist (formalLinear v t) 0<R↔dist t 0<R
    simp only [dist_zero_right,actualPlaneFrameLinear_norm v hv]
  rw [H]

end
end R604
