module
public import R604.ActualPlaneGraphChart
public import R604.ActualPlaneFrameFormula

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section

def unflattenPlaneGraph {n d:ℕ}(w:Ambient (d*n)):Matrix (Fin n) (Fin d) ℝ:=
  fun i j=>markerGroupDecode w j i

theorem unflattenPlaneGraph_encode {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ):
    unflattenPlaneGraph (markerGroupEncode (actualGraphVectors J))=J:=by
  ext i j
  simp [unflattenPlaneGraph,markerGroupDecode_encode,actualGraphVectors]

theorem encode_unflattenPlaneGraph {n d:ℕ}(w:Ambient (d*n)):
    markerGroupEncode (actualGraphVectors (unflattenPlaneGraph w))=w:=by
  have H:actualGraphVectors (unflattenPlaneGraph w)=markerGroupDecode w:=by
    funext i;ext j;rfl
  rw [H,markerGroupEncode_decode]

def planeGraphRangeFormula (n d:ℕ):SAExpr (n*n+d*n):=
    SAExpr.fixedAll (fun ij:Fin d×Fin n=>
      .eqZero ((∑k:Fin n,planeEntryVar n d ij.2 k*frameEntryVar n d ij.1 k)-frameEntryVar n d ij.1 ij.2))

def planeGraphPivotFormula {n d:ℕ}(e:Fin d↪Fin n):SAExpr (n*n+d*n):=
  SAExpr.fixedAll (fun ij:Fin d×Fin d=>
    .eqZero (frameEntryVar n d ij.2 (e ij.1)-MvPolynomial.C (if ij.1=ij.2 then 1 else 0)))

def planeGraphBoundFormula (n d:ℕ):SAExpr (n*n+d*n):=
  SAExpr.fixedAll (fun ij:Fin d×Fin n=>
      .conj (.neg (.gtZero (frameEntryVar n d ij.1 ij.2-1)))
        (.neg (.gtZero (-1-frameEntryVar n d ij.1 ij.2))))

def planeGraphChartFormula {n d:ℕ}(e:Fin d↪Fin n):SAExpr (n*n+d*n):=
  .conj (planeGraphRangeFormula n d) (.conj (planeGraphPivotFormula e) (planeGraphBoundFormula n d))

theorem planeGraphChartFormula_exact {n d:ℕ}(e:Fin d↪Fin n)(x:Ambient (n*n))(w:Ambient (d*n)):
    (planeGraphChartFormula e).holds (concatAmbient x w)↔
      ActualPlaneGraphChart (unflattenPlane x) e (unflattenPlaneGraph w):=by
  unfold planeGraphChartFormula planeGraphRangeFormula planeGraphPivotFormula planeGraphBoundFormula
  change (SAExpr.fixedAll _).holds _∧(SAExpr.fixedAll _).holds _∧(SAExpr.fixedAll _).holds _↔_
  rw [SAExpr.fixedAll_exact,SAExpr.fixedAll_exact,SAExpr.fixedAll_exact]
  unfold ActualPlaneGraphChart
  constructor
  · rintro ⟨hR,hP,hB⟩
    refine ⟨?_,?_,?_⟩
    · ext i j
      have H:=hR (j,i)
      change saEval _ _=0 at H
      simpa only [planeEval_sub,planeEval_sum,planeEval_mul,frameEntryVar_eval,planeEntryVar_eval,sub_eq_zero,Matrix.mul_apply,unflattenPlaneGraph] using H
    · ext i j
      have H:=hP (i,j)
      change saEval _ _=0 at H
      simpa only [planeEval_sub,frameEntryVar_eval,planeEval_C,sub_eq_zero,Matrix.submatrix_apply,id_eq,Matrix.one_apply,unflattenPlaneGraph] using H
    · intro i j
      have H:=hB (j,i)
      change ¬0<saEval _ _∧¬0<saEval _ _ at H
      have h1:saEval (1:MvPolynomial (Fin (n*n+d*n)) ℝ) (concatAmbient x w)=1:=by simp [saEval]
      have h2:saEval (-1:MvPolynomial (Fin (n*n+d*n)) ℝ) (concatAmbient x w)=-1:=by simp [saEval]
      simp only [planeEval_sub,frameEntryVar_eval,h1,h2,not_lt,sub_nonpos] at H
      exact abs_le.mpr ⟨H.2,H.1⟩
  · rintro ⟨hR,hP,hB⟩
    refine ⟨?_,?_,?_⟩
    · rintro ⟨j,i⟩
      change saEval _ _=0
      simp only [planeEval_sub,planeEval_sum,planeEval_mul,frameEntryVar_eval,planeEntryVar_eval,sub_eq_zero]
      exact congrFun (congrFun hR i) j
    · rintro ⟨i,j⟩
      change saEval _ _=0
      simp only [planeEval_sub,frameEntryVar_eval,planeEval_C,sub_eq_zero]
      exact congrFun (congrFun hP i) j
    · rintro ⟨j,i⟩
      change ¬0<saEval _ _∧¬0<saEval _ _
      have h1:saEval (1:MvPolynomial (Fin (n*n+d*n)) ℝ) (concatAmbient x w)=1:=by simp [saEval]
      have h2:saEval (-1:MvPolynomial (Fin (n*n+d*n)) ℝ) (concatAmbient x w)=-1:=by simp [saEval]
      simp only [planeEval_sub,frameEntryVar_eval,h1,h2,not_lt,sub_nonpos]
      exact ⟨(abs_le.mp (hB i j)).2,(abs_le.mp (hB i j)).1⟩

end
end R604
