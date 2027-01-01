module
public import R604.ActualLineFiniteNormTwo
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.Matrix

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace
noncomputable section

def planeSubspace {n:ℕ} (P:PlaneMatrix n):Submodule ℝ (Ambient n):=
  (P.mulVecLin.range).map (WithLp.linearEquiv 2 ℝ (Fin n→ℝ)).symm.toLinearMap

theorem planeSubspace_finrank {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    Module.finrank ℝ (planeSubspace P)=d:=by
  unfold planeSubspace
  rw [LinearEquiv.finrank_map_eq,Matrix.finrank_range_mulVecLin,hP.2.2]

theorem planeRange_eq_subspace {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    planeRange P=(planeSubspace P:Set (Ambient n)):=by
  ext x
  constructor
  · intro hx
    unfold planeSubspace
    refine Submodule.mem_map.mpr ⟨x.ofLp,?_,rfl⟩
    exact ⟨x.ofLp,funext hx⟩
  · intro hx
    obtain ⟨y,⟨z,rfl⟩,rfl⟩:=Submodule.mem_map.mp hx
    intro i
    change (P.mulVec (P.mulVec z)) i=(P.mulVec z) i
    rw [Matrix.mulVec_mulVec,hP.2.1]

def planeFrame {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    Ambient d≃ₗᵢ[ℝ] planeSubspace P:=by
  let b:=stdOrthonormalBasis ℝ (planeSubspace P)
  rw [planeSubspace_finrank P hP] at b
  exact b.repr.symm

def planeEmbedding {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    Ambient d→Ambient n:=fun t=>((planeFrame P hP t):Ambient n)

theorem planeEmbedding_isometry {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    Isometry (planeEmbedding P hP):=by
  apply Isometry.of_dist_eq
  intro x y
  exact (planeFrame P hP).dist_map x y

theorem planeEmbedding_range {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    Set.range (planeEmbedding P hP)=planeRange P:=by
  rw [planeRange_eq_subspace P hP]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact (planeFrame P hP t).property
  · intro hx
    refine ⟨(planeFrame P hP).symm ⟨x,hx⟩,?_⟩
    change ((planeFrame P hP ((planeFrame P hP).symm ⟨x,hx⟩)):Ambient n)=x
    rw [LinearIsometryEquiv.apply_symm_apply]

theorem planeEmbedding_norm {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P) (t:Ambient d):
    ‖planeEmbedding P hP t‖=‖t‖:=(planeFrame P hP).norm_map t

/-- Exact normalized Hausdorff measure in the manuscript's plane
integral equals the Euclidean Haar measure pushed by the actual frame. -/
theorem planeEmbedding_measure {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    Measure.map (planeEmbedding P hP) (volume:Measure (Ambient d))=
      (Measure.euclideanHausdorffMeasure d).restrict (planeRange P):=by
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
    (planeEmbedding_isometry P hP).map_euclideanHausdorffMeasure,planeEmbedding_range P hP]

end
end R604
