module
public import R604.ActualPlaneMaxMinor
public import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section
namespace R604
open Set Matrix MeasureTheory
open scoped Classical InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000

/-- A genuine graph chart whose selected coordinates are the
identity. The uniform entry bound is from the maximal-minor
construction, not a condition-number assumption. -/
def ActualPlaneGraphChart {n d:ℕ}(P:PlaneMatrix n)(e:Fin d↪Fin n)
    (J:Matrix (Fin n) (Fin d) ℝ):Prop:=
  P*J=J∧J.submatrix e id=1∧∀i j,|J i j|≤1

def actualGraphVectors {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ)(i:Fin d):Ambient n:=
  WithLp.toLp 2 (fun j=>J j i)

def actualGraphLinear {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ):Ambient d→L[ℝ] Ambient n:=
  formalLinear (actualGraphVectors J)

theorem actualGraphLinear_coord {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ)(t:Ambient d)(i:Fin n):
    actualGraphLinear J t i=∑j:Fin d,J i j*t j:=by
  unfold actualGraphLinear
  rw [formalLinear_apply]
  simp [actualGraphVectors,mul_comm]

theorem actual_plane_graph_chart_exists {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P):
    ∃e:Fin d↪Fin n,∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart P e J:=by
  let v:=actualPlaneGroupVectors n d (flattenPlane P)
  obtain ⟨hV,hRange⟩:=actualPlaneGroupVectors_spec P hP
  let B:=planeFrameMatrix v
  obtain ⟨e,J,hDet,hJ,hE,hBound⟩:=actual_frame_max_minor_graph B (planeFrameMatrix_gram v hV)
  have hPB:P*B=B:=by
    ext i j
    have H:=hRange j i
    change ∑k:Fin n,P i k*v j k=v j i at H
    exact H
  refine ⟨e,J,?_,hE,hBound⟩
  rw [hJ,←Matrix.mul_assoc,hPB]

theorem actualGraphLinear_projection {n d:ℕ}{P:PlaneMatrix n}{e:Fin d↪Fin n}
    {J:Matrix (Fin n) (Fin d) ℝ}(hJ:ActualPlaneGraphChart P e J)(t:Ambient d):
    coordinateProjection e (actualGraphLinear J t)=t:=by
  ext i
  change actualGraphLinear J t (e i)=t i
  rw [actualGraphLinear_coord]
  have H:∀j:Fin d,J (e i) j=(1:Matrix (Fin d) (Fin d) ℝ) i j:=fun j=>congrFun (congrFun hJ.2.1 i) j
  simp_rw [H]
  simp [Matrix.one_apply]

theorem actualGraphLinear_range {n d:ℕ}{P:PlaneMatrix n}{e:Fin d↪Fin n}
    {J:Matrix (Fin n) (Fin d) ℝ}(hP:IsPlaneProjection d P)(hJ:ActualPlaneGraphChart P e J):
    Set.range (actualGraphLinear J)=planeRange P:=by
  have hInj:Function.Injective (actualGraphLinear J):=by
    intro x y h
    have H:=congrArg (coordinateProjection e) h
    simpa only [actualGraphLinear_projection hJ] using H
  have hR:(actualGraphLinear J).toLinearMap.range≤planeSubspace P:=by
    rintro x ⟨t,rfl⟩
    change actualGraphLinear J t∈(planeSubspace P:Set (Ambient n))
    rw [←planeRange_eq_subspace P hP]
    intro i
    change ∑j:Fin n,P i j*actualGraphLinear J t j=actualGraphLinear J t i
    simp_rw [actualGraphLinear_coord]
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Finset.sum_mul]
    exact congrArg (fun r:ℝ=>r*t k) (congrFun (congrFun hJ.1 i) k)
  have hRank:Module.finrank ℝ (actualGraphLinear J).toLinearMap.range=d:=by
    rw [LinearMap.finrank_range_of_inj hInj,ambient_finrank]
  have hEq: (actualGraphLinear J).toLinearMap.range=planeSubspace P:=
    Submodule.eq_of_le_of_finrank_le hR (by rw [hRank,planeSubspace_finrank P hP])
  rw [planeRange_eq_subspace P hP,←hEq]
  rfl

theorem actualGraphLinear_unique {n d:ℕ}{P:PlaneMatrix n}{e:Fin d↪Fin n}
    {J K:Matrix (Fin n) (Fin d) ℝ}(hP:IsPlaneProjection d P)
    (hJ:ActualPlaneGraphChart P e J)(hK:ActualPlaneGraphChart P e K):
    J=K:=by
  have hEq:∀t,actualGraphLinear J t=actualGraphLinear K t:=by
    intro t
    have hR:actualGraphLinear J t∈Set.range (actualGraphLinear K):=by
      rw [actualGraphLinear_range hP hK,←actualGraphLinear_range hP hJ]
      exact ⟨t,rfl⟩
    obtain ⟨u,hu⟩:=hR
    have H:=congrArg (coordinateProjection e) hu
    rw [actualGraphLinear_projection hK,actualGraphLinear_projection hJ] at H
    subst u
    exact hu.symm
  ext i j
  have H:=congrArg (fun z:Ambient n=>z i) (hEq (EuclideanSpace.single j 1))
  simpa [actualGraphLinear_coord,PiLp.single_apply] using H

theorem actual_coordinateProjection_norm_le {n d:ℕ}(e:Fin d↪Fin n)(t:Ambient n):
    ‖coordinateProjection e t‖≤‖t‖:=by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change (∑i:Fin d,(t (e i))^2)≤_
  calc
    _=∑j∈(Finset.univ:Finset (Fin d)).map e,(t j)^2:=(Finset.sum_map _ e _).symm
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem actualGraphLinear_norm_lower {n d:ℕ}{P:PlaneMatrix n}{e:Fin d↪Fin n}
    {J:Matrix (Fin n) (Fin d) ℝ}(hJ:ActualPlaneGraphChart P e J)(t:Ambient d):
    ‖t‖≤‖actualGraphLinear J t‖:=by
  have H:=actual_coordinateProjection_norm_le e (actualGraphLinear J t)
  simpa only [actualGraphLinear_projection hJ] using H

end
end R604
