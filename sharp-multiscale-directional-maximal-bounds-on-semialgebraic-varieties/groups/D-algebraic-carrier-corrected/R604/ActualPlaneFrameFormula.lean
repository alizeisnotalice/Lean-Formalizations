module
public import R604.ActualPlaneFrameCompact
public import R604.ActualFixedFormulaAssembly

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section

def unflattenPlane {n:ℕ}(v:Ambient (n*n)):PlaneMatrix n:=
  fun i j=>v (finProdFinEquiv (i,j))

theorem unflattenPlane_flatten {n:ℕ}(P:PlaneMatrix n):unflattenPlane (flattenPlane P)=P:=by
  ext i j
  change P (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2=P i j
  rw [Equiv.symm_apply_apply]

theorem flattenPlane_unflatten {n:ℕ}(v:Ambient (n*n)):flattenPlane (unflattenPlane v)=v:=by
  ext i
  simp only [flattenPlane,unflattenPlane,PiLp.toLp_apply]
  rw [Prod.eta,Equiv.apply_symm_apply]

def planeEntryVar (n d:ℕ)(i j:Fin n):MvPolynomial (Fin (n*n+d*n)) ℝ:=
  MvPolynomial.X (Fin.castAdd (d*n) (finProdFinEquiv (i,j)))

def frameEntryVar (n d:ℕ)(i:Fin d)(j:Fin n):MvPolynomial (Fin (n*n+d*n)) ℝ:=
  MvPolynomial.X (Fin.natAdd (n*n) (finProdFinEquiv (i,j)))

def actualPlaneFrameFormula (n d:ℕ):SAExpr (n*n+d*n):=
  .conj
    (SAExpr.fixedAll (fun ij:Fin d×Fin d=>
      .eqZero ((∑k:Fin n,frameEntryVar n d ij.1 k*frameEntryVar n d ij.2 k)-
        MvPolynomial.C (if ij.1=ij.2 then 1 else 0))))
    (SAExpr.fixedAll (fun ij:Fin d×Fin n=>
      .eqZero ((∑k:Fin n,planeEntryVar n d ij.2 k*frameEntryVar n d ij.1 k)-frameEntryVar n d ij.1 ij.2)))

theorem planeEntryVar_eval {n d:ℕ}(x:Ambient (n*n))(w:Ambient (d*n))(i j:Fin n):
    saEval (planeEntryVar n d i j) (concatAmbient x w)=unflattenPlane x i j:=by
  simp [planeEntryVar,saEval,concatAmbient,unflattenPlane]

theorem frameEntryVar_eval {n d:ℕ}(x:Ambient (n*n))(w:Ambient (d*n))(i:Fin d)(j:Fin n):
    saEval (frameEntryVar n d i j) (concatAmbient x w)=markerGroupDecode w i j:=by
  simp [frameEntryVar,saEval,concatAmbient,markerGroupDecode]

theorem planeEval_sub {n:ℕ}(p q:MvPolynomial (Fin n) ℝ)(x:Ambient n):
    saEval (p-q) x=saEval p x-saEval q x:=by simp [saEval]
theorem planeEval_mul {n:ℕ}(p q:MvPolynomial (Fin n) ℝ)(x:Ambient n):
    saEval (p*q) x=saEval p x*saEval q x:=by simp [saEval]
theorem planeEval_sum {n:ℕ}{ι:Type*}(I:Finset ι)(p:ι→MvPolynomial (Fin n) ℝ)(x:Ambient n):
    saEval (∑i∈I,p i) x=∑i∈I,saEval (p i) x:=by simp [saEval]
theorem planeEval_C {n:ℕ}(r:ℝ)(x:Ambient n):
    saEval (MvPolynomial.C r) x=r:=by simp [saEval]

theorem actualPlaneFrameFormula_exact {n d:ℕ}(x:Ambient (n*n))(w:Ambient (d*n)):
    (actualPlaneFrameFormula n d).holds (concatAmbient x w)↔w∈actualPlaneFrameSet (unflattenPlane x):=by
  unfold actualPlaneFrameFormula
  change ((SAExpr.fixedAll _).holds _∧(SAExpr.fixedAll _).holds _)↔_
  rw [SAExpr.fixedAll_exact,SAExpr.fixedAll_exact]
  change _↔Orthonormal ℝ (markerGroupDecode w)∧∀i,markerGroupDecode w i∈planeRange (unflattenPlane x)
  rw [orthonormal_iff_ite]
  constructor
  · rintro ⟨hO,hP⟩
    constructor
    · intro i j
      have H:=hO (i,j)
      change saEval _ _=0 at H
      simp only [planeEval_sub,planeEval_sum,planeEval_mul,frameEntryVar_eval,planeEval_C,sub_eq_zero] at H
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct,mul_comm] using H
    · intro i j
      have H:=hP (i,j)
      change saEval _ _=0 at H
      simp only [planeEval_sub,planeEval_sum,planeEval_mul,frameEntryVar_eval,planeEntryVar_eval,sub_eq_zero] at H
      exact H
  · rintro ⟨hO,hP⟩
    constructor
    · rintro ⟨i,j⟩
      change saEval _ _=0
      simp only [planeEval_sub,planeEval_sum,planeEval_mul,frameEntryVar_eval,planeEval_C,sub_eq_zero]
      have H:=hO i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at H
      simpa [dotProduct,mul_comm] using H
    · rintro ⟨i,j⟩
      change saEval _ _=0
      simp only [planeEval_sub,planeEval_sum,planeEval_mul,frameEntryVar_eval,planeEntryVar_eval,sub_eq_zero]
      exact hP i j

end
end R604
