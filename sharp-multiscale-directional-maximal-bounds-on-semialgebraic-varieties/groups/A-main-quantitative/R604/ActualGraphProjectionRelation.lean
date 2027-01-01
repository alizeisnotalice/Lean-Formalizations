module
public import R604.ActualGraphProjectionUnique
public import R604.ActualPlaneGraphChartFormula
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

theorem actual_graph_chart_projection_relation {n d:ℕ}(e:Fin d↪Fin n)
    (P:PlaneMatrix n)(J:Matrix (Fin n) (Fin d) ℝ)(hJ:ActualPlaneGraphChart P e J):
    IsPlaneProjection d P↔P.transpose=P∧P=J*(P.submatrix e id):=by
  constructor
  · intro hP
    refine ⟨hP.1,?_⟩
    ext i k
    let v:Ambient n:=WithLp.toLp 2 (fun l:Fin n=>P l k)
    have hv:v∈planeRange P:=by
      intro l
      change (P*P) l k=P l k
      rw [hP.2.1]
    rw [←actualGraphLinear_range hP hJ] at hv
    obtain ⟨t,ht⟩:=hv
    have H:=congrArg (coordinateProjection e) ht
    rw [actualGraphLinear_projection hJ] at H
    have Ht:∀j:Fin d,t j=P (e j) k:=fun j=>congrArg (fun z:Ambient d=>z j) H
    have Hi:=congrArg (fun z:Ambient n=>z i) ht
    change actualGraphLinear J t i=P i k at Hi
    rw [actualGraphLinear_coord] at Hi
    simp_rw [Ht] at Hi
    exact Hi.symm
  · rintro ⟨hS,hF⟩
    refine ⟨hS,?_,?_⟩
    · calc
        P*P=P*(J*(P.submatrix e id)):=congrArg (fun T:PlaneMatrix n=>P*T) hF
        _=(P*J)*(P.submatrix e id):=(Matrix.mul_assoc _ _ _).symm
        _=P:=by rw [hJ.1,←hF]
    · have hRankJ:J.rank=d:=by
        apply le_antisymm J.rank_le_width
        have H:=Matrix.rank_submatrix_le_of_finite_width J e id
        rw [hJ.2.1,Matrix.rank_one,Fintype.card_fin] at H
        exact H
      apply le_antisymm
      · calc
          P.rank=(J*(P.submatrix e id)).rank:=congrArg Matrix.rank hF
          _≤J.rank:=Matrix.rank_mul_le_left _ _
          _=d:=hRankJ
      · have H:=Matrix.rank_mul_le_left P J
        rw [hJ.1,hRankJ] at H
        exact H

def planeGraphProjectionRelationFormula {n d:ℕ}(e:Fin d↪Fin n):SAExpr (n*n+d*n):=
  .conj (planeGraphChartFormula e)
    (.conj (SAExpr.fixedAll (fun ij:Fin n×Fin n=>
      .eqZero (planeEntryVar n d ij.1 ij.2-planeEntryVar n d ij.2 ij.1)))
      (SAExpr.fixedAll (fun ik:Fin n×Fin n=>
        .eqZero (planeEntryVar n d ik.1 ik.2-
          ∑j:Fin d,frameEntryVar n d j ik.1*planeEntryVar n d (e j) ik.2))))

theorem planeGraphProjectionRelationFormula_exact {n d:ℕ}(e:Fin d↪Fin n)
    (x:Ambient (n*n))(w:Ambient (d*n)):
    (planeGraphProjectionRelationFormula e).holds (concatAmbient x w)↔
    IsPlaneProjection d (unflattenPlane x)∧ActualPlaneGraphChart (unflattenPlane x) e (unflattenPlaneGraph w):=by
  unfold planeGraphProjectionRelationFormula
  change (planeGraphChartFormula e).holds _ ∧ (SAExpr.fixedAll _).holds _ ∧ (SAExpr.fixedAll _).holds _↔_
  rw [planeGraphChartFormula_exact,SAExpr.fixedAll_exact,SAExpr.fixedAll_exact]
  constructor
  · rintro ⟨hC,hS,hF⟩
    refine ⟨(actual_graph_chart_projection_relation _ _ _ hC).mpr ⟨?_,?_⟩,hC⟩
    · ext i j
      have H:=hS (j,i)
      change saEval _ _=0 at H
      simpa only [planeEval_sub,planeEntryVar_eval,sub_eq_zero,Matrix.transpose_apply] using H
    · ext i j
      have H:=hF (i,j)
      change saEval _ _=0 at H
      simpa only [planeEval_sub,planeEval_sum,planeEval_mul,planeEntryVar_eval,frameEntryVar_eval,
        sub_eq_zero,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,unflattenPlaneGraph] using H
  · rintro ⟨hP,hC⟩
    obtain ⟨hS,hF⟩:=(actual_graph_chart_projection_relation _ _ _ hC).mp hP
    refine ⟨hC,?_,?_⟩
    · rintro ⟨j,i⟩
      change saEval _ _=0
      simp only [planeEval_sub,planeEntryVar_eval,sub_eq_zero]
      exact congrFun (congrFun hS i) j
    · rintro ⟨i,j⟩
      change saEval _ _=0
      simp only [planeEval_sub,planeEval_sum,planeEval_mul,planeEntryVar_eval,frameEntryVar_eval,sub_eq_zero]
      exact congrFun (congrFun hF i) j
end
end R604
