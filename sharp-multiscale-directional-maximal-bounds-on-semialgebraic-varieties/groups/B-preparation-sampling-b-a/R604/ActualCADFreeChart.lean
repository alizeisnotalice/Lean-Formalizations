module
public import R604.ActualCADAnalyticSelectedRoot
public import R604.ActualCADCoordinateQE
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
namespace R604
open Set Filter Polynomial MeasureTheory
open scoped Classical Topology
noncomputable section

def ambientCoordCLM {n:ℕ}(i:Fin n):Ambient n→L[ℝ]ℝ:=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n=>ℝ)).toContinuousLinearMap

theorem ambientCoordCLM_eval {n:ℕ}(i:Fin n)(x:Ambient n):ambientCoordCLM i x=x i:=rfl

theorem ambientCoordinate_analytic {n:ℕ}(i:Fin n)(x:Ambient n):
    AnalyticAt ℝ (fun y:Ambient n=>y i) x:=(ambientCoordCLM i).analyticAt x

theorem analyticAt_ambient_of_coord {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {n:ℕ}(f:E→Ambient n)(x:E)
    (h:∀j,AnalyticAt ℝ (fun y=>f y j) x):
    AnalyticAt ℝ f x:=by
  have H:=AnalyticAt.pi h
  have H':= ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n=>ℝ)).symm.toContinuousLinearMap.analyticAt
      (fun j=>f x j)).comp H
  exact H'

theorem parameterBase_analytic {n:ℕ}(x:Ambient (n+1)):
    AnalyticAt ℝ (parameterBase (n:=n)) x:=by
  apply analyticAt_ambient_of_coord
  intro j
  exact ambientCoordinate_analytic j.castSucc x

theorem ambient_finrank (n:ℕ):Module.finrank ℝ (Ambient n)=n:=by simp [Ambient]

/-- Free-coordinate charts use an actual open domain and analytic coordinate
maps; the designated coordinate projection is inverse on that domain. -/
structure CADFreeChart {n:ℕ}(S:Set (Ambient n)) where
  m:ℕ
  e:Fin m↪Fin n
  U:Set (Ambient m)
  openU:IsOpen U
  nonemptyU:U.Nonempty
  f:Ambient m→Ambient n
  range_eq:f '' U=S
  inverse_coordinates:∀x∈U,coordinateProjection e (f x)=x
  analytic_coordinates:∀x∈U,∀j,AnalyticAt ℝ (fun y=>f y j) x

theorem CADFreeChart.analyticOnNhd {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S):
    AnalyticOnNhd ℝ A.f A.U:=fun x hx=>analyticAt_ambient_of_coord A.f x (A.analytic_coordinates x hx)

theorem CADFreeChart.continuousOn {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S):
    ContinuousOn A.f A.U:=A.analyticOnNhd.continuousOn

theorem CADFreeChart.mapsTo {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S):
    MapsTo A.f A.U S:=by
  intro x hx
  have H:A.f x∈A.f '' A.U:=⟨x,hx,rfl⟩
  exact Eq.mp (congrArg (fun T:Set (Ambient n)=>A.f x∈T) A.range_eq) H

theorem CADFreeChart.coordinate_image {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S):
    coordinateProjection A.e '' S=A.U:=by
  calc
    coordinateProjection A.e '' S=coordinateProjection A.e '' (A.f '' A.U):=
      congrArg (Set.image (coordinateProjection A.e)) A.range_eq.symm
    _=A.U:=by
      rw [Set.image_image]
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        change coordinateProjection A.e (A.f x)∈A.U
        rw [A.inverse_coordinates x hx]
        exact hx
      · intro hz
        exact ⟨z,hz,A.inverse_coordinates z hz⟩

theorem CADFreeChart.dimensionExact {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S):
    realDimensionEq S A.m:=by
  refine ⟨⟨A.e,?_⟩,?_⟩
  · rw [A.coordinate_image,A.openU.interior_eq]
    exact A.nonemptyU
  · intro j hj
    rintro ⟨e,hInt⟩
    let g:Ambient A.m→Ambient j:=fun x=>coordinateProjection e (A.f x)
    have hg:AnalyticOnNhd ℝ g A.U:=by
      intro x hx
      apply analyticAt_ambient_of_coord
      intro i
      exact (A.analytic_coordinates x hx (e i))
    have H:=hg.differentiableOn.dimH_image_le
    have HE:g '' A.U=coordinateProjection e '' S:=by
      calc
        g '' A.U=coordinateProjection e '' (A.f '' A.U):=by rw [Set.image_image]
        _=coordinateProjection e '' S:=congrArg (Set.image (coordinateProjection e)) A.range_eq
    rw [HE,Real.dimH_of_nonempty_interior hInt,ambient_finrank] at H
    have hUpper:=dimH_mono (show A.U⊆Set.univ from Set.subset_univ _)
    rw [Real.dimH_univ_eq_finrank,ambient_finrank] at hUpper
    have contra: (j:ENNReal)≤(A.m:ENNReal):=H.trans hUpper
    exact (not_le_of_gt hj) (by exact_mod_cast contra)

theorem CADFreeChart.domain_quantitative {n D:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    (hS:SemialgebraicComplexity D S):
    SemialgebraicComplexity (cadExistBlockBudget A.m n (D+2*A.m+2)) A.U:=by
  obtain ⟨a,hA,hD,he⟩:=hS
  obtain ⟨b,hb,hd,hbe⟩:=actual_cad_coordinate_quantitative_qe a hA hD A.e
  rw [he,A.coordinate_image] at hbe
  exact ⟨b,hb,hd,hbe⟩

end
end R604
