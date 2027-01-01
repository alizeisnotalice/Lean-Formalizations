module
public import R604.ActualPlaneGraphChartFormula
public import R604.ActualPlaneAffineFiberDimension

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def planeDirectionChartSubst (n d:ℕ):Fin (n*n+d*n)→MvPolynomial (Fin ((n*n+n)+d*n)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd (d*n) (Fin.castAdd n i)))
    (fun j=>MvPolynomial.X (Fin.natAdd (n*n+n) j))

theorem planeDirectionChartSubst_eval {n d:ℕ}(x:Ambient (n*n))(v:Ambient n)(w:Ambient (d*n)):
    saPolynomialMap (planeDirectionChartSubst n d) (concatAmbient (concatAmbient x v) w)=concatAmbient x w:=by
  ext i
  induction i using Fin.addCases <;> simp [planeDirectionChartSubst,saPolynomialMap,saEval,concatAmbient]

def planeDirectionValueVar (n d:ℕ)(i:Fin n):MvPolynomial (Fin ((n*n+n)+d*n)) ℝ:=
  MvPolynomial.X (Fin.castAdd (d*n) (Fin.natAdd (n*n) i))

def planeDirectionMatrixVar (n d:ℕ)(i:Fin n)(j:Fin d):MvPolynomial (Fin ((n*n+n)+d*n)) ℝ:=
  MvPolynomial.X (Fin.natAdd (n*n+n) (finProdFinEquiv (j,i)))

theorem planeDirectionValueVar_eval {n d:ℕ}(x:Ambient (n*n))(v:Ambient n)(w:Ambient (d*n))(i:Fin n):
    saEval (planeDirectionValueVar n d i) (concatAmbient (concatAmbient x v) w)=v i:=by
  simp [planeDirectionValueVar,saEval,concatAmbient]

theorem planeDirectionMatrixVar_eval {n d:ℕ}(x:Ambient (n*n))(v:Ambient n)(w:Ambient (d*n))(i:Fin n)(j:Fin d):
    saEval (planeDirectionMatrixVar n d i j) (concatAmbient (concatAmbient x v) w)=unflattenPlaneGraph w i j:=by
  simp [planeDirectionMatrixVar,saEval,concatAmbient,unflattenPlaneGraph,markerGroupDecode]

def planeDirectionValueFormula {n d:ℕ}(ω:Ambient d):SAExpr ((n*n+n)+d*n):=
  SAExpr.fixedAll (fun i:Fin n=>.eqZero ((∑j:Fin d,planeDirectionMatrixVar n d i j*MvPolynomial.C (ω j))-
    planeDirectionValueVar n d i))

theorem planeDirectionValueFormula_exact {n d:ℕ}(ω:Ambient d)(x:Ambient (n*n))(v:Ambient n)(w:Ambient (d*n)):
    (planeDirectionValueFormula ω).holds (concatAmbient (concatAmbient x v) w)↔
      v=actualGraphLinear (unflattenPlaneGraph w) ω:=by
  unfold planeDirectionValueFormula
  rw [SAExpr.fixedAll_exact]
  constructor
  · intro H
    ext i
    have HH:=H i
    change saEval _ _=0 at HH
    simp only [planeEval_sub,planeEval_sum,planeEval_mul,planeEval_C,planeDirectionValueVar_eval,
      planeDirectionMatrixVar_eval,sub_eq_zero] at HH
    rw [actualGraphLinear_coord]
    exact HH.symm
  · intro H i
    change saEval _ _=0
    simp only [planeEval_sub,planeEval_sum,planeEval_mul,planeEval_C,planeDirectionValueVar_eval,
      planeDirectionMatrixVar_eval,sub_eq_zero]
    rw [H,actualGraphLinear_coord]

def planeDirectionPreFormula {n d:ℕ}(e:Fin d↪Fin n)(ω:Ambient d):SAExpr ((n*n+n)+d*n):=
  .conj ((planeGraphChartFormula e).subst (planeDirectionChartSubst n d)) (planeDirectionValueFormula ω)

theorem planeDirectionPreFormula_exact {n d:ℕ}(e:Fin d↪Fin n)(ω:Ambient d)
    (x:Ambient (n*n))(v:Ambient n)(w:Ambient (d*n)):
    (planeDirectionPreFormula e ω).holds (concatAmbient (concatAmbient x v) w)↔
      ActualPlaneGraphChart (unflattenPlane x) e (unflattenPlaneGraph w)∧v=actualGraphLinear (unflattenPlaneGraph w) ω:=by
  unfold planeDirectionPreFormula
  change ((planeGraphChartFormula e).subst _).holds _∧_↔_
  rw [SAExpr.subst_holds,planeDirectionChartSubst_eval,planeGraphChartFormula_exact,planeDirectionValueFormula_exact]

theorem planeDirectionChartSubst_degree (n d:ℕ)(i:Fin (n*n+d*n)):
    (planeDirectionChartSubst n d i).totalDegree≤1:=by induction i using Fin.addCases <;> simp [planeDirectionChartSubst]

theorem planeDirectionValueFormula_bound {n d:ℕ}(ω:Ambient d):
    (planeDirectionValueFormula (n:=n) ω).size≤1+3*n∧(planeDirectionValueFormula (n:=n) ω).degree≤2:=by
  have H:=SAExpr.fixedAll_bound (D:=2) (fun i:Fin n=>SAExpr.eqZero ((∑j:Fin d,planeDirectionMatrixVar n d i j*MvPolynomial.C (ω j))-
    planeDirectionValueVar n d i)) (by
      intro i
      refine ⟨by simp [SAExpr.size],?_⟩
      change _≤2
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · apply MvPolynomial.totalDegree_finsetSum_le
        intro j _
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [planeDirectionMatrixVar])
      · simp [planeDirectionValueVar])
  simpa [planeDirectionValueFormula,Nat.mul_comm] using H

/-- Eliminate the actual graph-matrix variables. For every fixed
ω the true set of directions has the same formula complexity
bound, depending only on ambient dimensions and the chart. -/
theorem actual_plane_direction_formula {n d:ℕ}(e:Fin d↪Fin n):
    ∃C:ℕ,∀ω:Ambient d,∃A:SAExpr (n*n+n),A.size≤C∧A.degree≤C∧
      ∀x:Ambient (n*n),∀v:Ambient n,A.holds (concatAmbient x v)↔
        ∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart (unflattenPlane x) e J∧v=actualGraphLinear J ω:=by
  let B:=max ((planeGraphChartFormula e).size+3*n+2) ((planeGraphChartFormula e).degree+2)
  refine ⟨cadExistBlockBudget (n*n+n) (d*n) B,?_⟩
  intro ω
  let F:=planeDirectionPreFormula e ω
  have hV:=planeDirectionValueFormula_bound (n:=n) ω
  have hS:F.size≤B:=by simp only [F,planeDirectionPreFormula,SAExpr.size,SAExpr.subst_size,B];omega
  have hDG:=SAExpr.subst_degree (L:=1) (planeDirectionChartSubst n d) (planeDirectionChartSubst_degree n d) (planeGraphChartFormula e)
  have hD:F.degree≤B:=by
    simp only [F,planeDirectionPreFormula,SAExpr.degree,B,max_le_iff]
    simp only [Nat.mul_one] at hDG
    exact ⟨hDG.trans (by omega),hV.2.trans (by omega)⟩
  obtain ⟨A,hAS,hAD,hA⟩:=actual_cad_quantitative_block_existential F hS hD
  refine ⟨A,hAS,hAD,fun x v=>?_⟩
  rw [hA]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨unflattenPlaneGraph w,(planeDirectionPreFormula_exact e ω x v w).mp h⟩
  · rintro ⟨J,hJ,hv⟩
    refine ⟨markerGroupEncode (actualGraphVectors J),?_⟩
    apply (planeDirectionPreFormula_exact e ω x v _).mpr
    rw [unflattenPlaneGraph_encode]
    exact ⟨hJ,hv⟩

end
end R604
