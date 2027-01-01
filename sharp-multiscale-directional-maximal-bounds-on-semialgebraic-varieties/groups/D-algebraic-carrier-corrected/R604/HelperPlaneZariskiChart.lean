module
public import R604.PublicPaperVocabulary
public import R604.HelperPlanePluckerReconstruction
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1100000

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlanePluckerChartCarrier

def actualPlanePluckerChartFormula {n d:ℕ}(A:SAExpr (pluckerCount n d))(b:Fin d↪Fin n):
    SAExpr (pluckerCount n d+n*n):=
  .conj ((SAExpr.conj A (pluckerChartExactFormula b)).subst (fun i=>X (Fin.castAdd (n*n) i)))
    ((planeGraphProjectionRelationFormula b).subst (pluckerGraphSubst b))

theorem actualPlanePluckerChartFormula_exact {n d:ℕ}(A:SAExpr (pluckerCount n d))(b:Fin d↪Fin n)
    (q:Ambient (pluckerCount n d))(x:Ambient (n*n)):
    (actualPlanePluckerChartFormula A b).holds (concatAmbient q x)↔
      A.holds q ∧ q=actualPluckerVector (pluckerChartMatrix b q) ∧
      IsPlaneProjection d (unflattenPlane x) ∧ ActualPlaneGraphChart (unflattenPlane x) b (pluckerChartMatrix b q):=by
  unfold actualPlanePluckerChartFormula
  rw [SAExpr.holds,SAExpr.subst_holds,pluckerGraphSubst_exact]
  have H:saPolynomialMap (fun i:Fin (pluckerCount n d)=>X (Fin.castAdd (n*n) i)) (concatAmbient q x)=q:=by
    ext i; simp [saPolynomialMap,saEval,concatAmbient]
  rw [H,SAExpr.holds,pluckerChartExactFormula_exact,and_assoc]

theorem actualPlanePluckerChartCarrier_spec {n d k D:ℕ}(Z:Set (Ambient (pluckerCount n d)))
    (hZ:SemialgebraicComplexity D Z)(hCone:actualRealCone Z)(hDim:realDimensionLE Z (k+1))
    (b:Fin d↪Fin n):
    (∃E:ℕ,SemialgebraicComplexity E (flattenPlane '' actualPlanePluckerChartCarrier Z b))∧
    realDimensionLE (flattenPlane '' actualPlanePluckerChartCarrier Z b) k:=by
  let C:=actualConeSlice Z (pluckerIndex n d b)
  obtain ⟨D',A,hAS,hAD,hA⟩:=actual_cone_slice_complexity hZ (pluckerIndex n d b)
  let B:=actualPlanePluckerChartFormula A b
  have hGraph:coordinateProjection (Fin.natAddEmb (pluckerCount n d) (m:=n*n)) '' B.denotation=
      flattenPlane '' actualPlanePluckerChartCarrier Z b:=by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨q,x,rfl⟩:=actual_concat_decomp (a:=pluckerCount n d) (b:=n*n) z
      obtain ⟨hq,hQ,hP,hJ⟩:=(actualPlanePluckerChartFormula_exact A b q x).mp hz
      have hq':q∈C:=by
        change q∈actualConeSlice Z (pluckerIndex n d b)
        rw [←hA];exact hq
      exact ⟨unflattenPlane x,⟨q,hq',hQ,hP,hJ⟩,by rw [flattenPlane_unflatten,actual_concat_suffix]⟩
    · rintro ⟨P,⟨q,hq,hQ,hP,hJ⟩,rfl⟩
      refine ⟨concatAmbient q (flattenPlane P),?_,actual_concat_suffix _ _⟩
      apply (actualPlanePluckerChartFormula_exact A b _ _).mpr
      rw [unflattenPlane_flatten]
      exact ⟨by change q∈A.denotation;rw [hA];exact hq,hQ,hP,hJ⟩
  have hFin:∀q:Ambient (pluckerCount n d),Set.Finite {z∈B.denotation|wallPrefix z=q}:=by
    intro q
    apply Set.Subsingleton.finite
    intro z hz w hw
    obtain ⟨q',x,rfl⟩:=actual_concat_decomp (a:=pluckerCount n d) (b:=n*n) z
    obtain ⟨q'',y,rfl⟩:=actual_concat_decomp (a:=pluckerCount n d) (b:=n*n) w
    have h1:q'=q:=(actual_concat_prefix q' x).symm.trans hz.2
    have h2:q''=q:=(actual_concat_prefix q'' y).symm.trans hw.2
    subst q'; subst q''
    obtain ⟨_,_,hP,hJ⟩:=(actualPlanePluckerChartFormula_exact A b q x).mp hz.1
    obtain ⟨_,_,hP',hJ'⟩:=(actualPlanePluckerChartFormula_exact A b q y).mp hw.1
    have hp:=actual_graph_projection_unique hP hP' hJ hJ'
    have Hx:=congrArg flattenPlane hp
    rw [flattenPlane_unflatten,flattenPlane_unflatten] at Hx
    rw [Hx]
  have hBase:wallPrefix '' B.denotation⊆C:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,x,rfl⟩:=actual_concat_decomp (a:=pluckerCount n d) (b:=n*n) z
    rw [actual_concat_prefix]
    change q∈actualConeSlice Z (pluckerIndex n d b)
    rw [←hA]
    exact ((actualPlanePluckerChartFormula_exact A b q x).mp hz).1
  obtain ⟨E,hE,hED,hEq⟩:=actual_cad_coordinate_quantitative_qe B (D:=max B.size B.degree)
    (le_max_left _ _) (le_max_right _ _) (Fin.natAddEmb (pluckerCount n d) (m:=n*n))
  refine ⟨⟨max E.size E.degree,E,le_max_left _ _,le_max_right _ _,hEq.trans hGraph⟩,?_⟩
  rw [←hGraph]
  exact actual_sa_finite_fiber_suffix_dimension
    (D:=max B.size B.degree) ⟨B,le_max_left _ _,le_max_right _ _,rfl⟩ hFin hBase
      (actual_cone_slice_dimension hCone hDim _)

end
end R604
