module
public import R604.ActualTriangularCarrierDimension

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadFullPrefixPolynomial {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ):
    MvPolynomial (Fin n) ℝ:=
  MvPolynomial.rename (fun i:Fin (j.val+1)=>⟨i.val,i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩) p

theorem cadFullPrefixPolynomial_eval {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):
    saEval (cadFullPrefixPolynomial j p) x=(cadEquationFiber j p x).eval (x j):=by
  rw [cadEquationFiber,splitLastPolynomial_eval]
  unfold cadFullPrefixPolynomial saEval
  rw [MvPolynomial.eval_rename]
  have H:((fun i:Fin n=>x i) ∘ fun i:Fin (j.val+1)=>⟨i.val,i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩)=
      (fun i=>(concatAmbient (cadPrefixBefore j x) (scalarPoint (x j))) i):=by
    funext i
    induction i using Fin.lastCases with
    | last=>rw [concatAmbient_last];rfl
    | cast i=>rw [concatAmbient_cast];rfl
  rw [H]

theorem cadFullPrefixPolynomial_degree {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ):
    (cadFullPrefixPolynomial j p).totalDegree≤p.totalDegree:=MvPolynomial.totalDegree_rename_le _ _

def cadLastDerivativeAtom {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):MvPolynomial (Fin (n+1)) ℝ:=
  cadDerivativeAtomPolynomial (D:=p.totalDegree+1) (fun _:Fin 1=>p) (0,⟨1,by omega⟩)

theorem cadLastDerivativeAtom_specialize {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n):
    parameterPolynomialSpecialize (splitLastPolynomial (cadLastDerivativeAtom p)) x=
      (parameterPolynomialSpecialize (splitLastPolynomial p) x).derivative:=by
  unfold cadLastDerivativeAtom
  rw [cadDerivativeAtomPolynomial_specialize _ (fun _=>Nat.le_succ _),
    cadSpecializedRealPolynomial_iterated_derivative]
  rfl

theorem cadLastDerivativeAtom_degree {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):
    (cadLastDerivativeAtom p).totalDegree≤2*(p.totalDegree+1):=
  cadDerivativeAtomPolynomial_degree _ (fun _=>Nat.le_succ _) _

theorem cadFullPrefixDerivative_eval {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):
    saEval (cadFullPrefixPolynomial j (cadLastDerivativeAtom p)) x=
      (cadEquationFiber j p x).derivative.eval (x j):=by
  rw [cadFullPrefixPolynomial_eval,cadEquationFiber,cadLastDerivativeAtom_specialize,cadEquationFiber]

def cadNonfreeCoords {n m:ℕ}(e:Fin m↪Fin n):Finset (Fin n):=
  Finset.univ.filter (fun j=>j∉Set.range e)

def cadTriangularJacobian {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ):MvPolynomial (Fin n) ℝ:=
  ∏j∈cadNonfreeCoords e,cadFullPrefixPolynomial j (cadLastDerivativeAtom (eqn j))

theorem mvTotalDegree_finset_prod_le {ι σ:Type*}(T:Finset ι)(p:ι→MvPolynomial σ ℝ)(B:ℕ)
    (h:∀i∈T,(p i).totalDegree≤B):(∏i∈T,p i).totalDegree≤T.card*B:=by
  induction T using Finset.induction_on with
  | empty=>simp
  | insert i T hi ih=>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      have h1:=h i (Finset.mem_insert_self _ _)
      have h2:=ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
      omega)

theorem cadTriangularJacobian_degree {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B):
    (cadTriangularJacobian e eqn).totalDegree≤n*(2*(B+1)):=by
  unfold cadTriangularJacobian
  apply (mvTotalDegree_finset_prod_le _ _ (2*(B+1)) ?_).trans
  · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
  · intro j hj
    exact (cadFullPrefixPolynomial_degree _ _).trans
      ((cadLastDerivativeAtom_degree _).trans (by gcongr;exact hB j))

theorem cadTriangularJacobian_eval {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):
    saEval (cadTriangularJacobian e eqn) x=
      ∏j∈cadNonfreeCoords e,(cadEquationFiber j (eqn j) x).derivative.eval (x j):=by
  unfold cadTriangularJacobian
  change MvPolynomial.eval _ _=_
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact cadFullPrefixDerivative_eval i (eqn i) x

theorem cadTriangularJacobian_ne_zero_iff {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):
    saEval (cadTriangularJacobian e eqn) x≠0↔
      ∀j,j∉Set.range e→(cadEquationFiber j (eqn j) x).derivative.eval (x j)≠0:=by
  rw [cadTriangularJacobian_eval,Finset.prod_ne_zero_iff]
  simp [cadNonfreeCoords]

def cadCastSuccPolynomial {n:ℕ}(p:MvPolynomial (Fin n) ℝ):MvPolynomial (Fin (n+1)) ℝ:=
  MvPolynomial.rename Fin.castSucc p

theorem cadCastSuccPolynomial_eval {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x:Ambient (n+1)):
    saEval (cadCastSuccPolynomial p) x=saEval p (parameterBase x):=by
  unfold cadCastSuccPolynomial saEval
  rw [MvPolynomial.eval_rename]
  rfl

theorem cadCastSuccPolynomial_degree {n:ℕ}(p:MvPolynomial (Fin n) ℝ):
    (cadCastSuccPolynomial p).totalDegree≤p.totalDegree:=MvPolynomial.totalDegree_rename_le _ _

def cadJacobianInversePolynomial {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ):MvPolynomial (Fin (n+1)) ℝ:=
  MvPolynomial.X (Fin.last n)*cadCastSuccPolynomial (cadTriangularJacobian e eqn)-1

theorem cadJacobianInversePolynomial_eval {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient (n+1)):
    saEval (cadJacobianInversePolynomial e eqn) x=
      x (Fin.last n)*saEval (cadTriangularJacobian e eqn) (parameterBase x)-1:=by
  unfold cadJacobianInversePolynomial
  change MvPolynomial.eval _ _=_
  rw [map_sub,map_mul,MvPolynomial.eval_X,map_one]
  change x (Fin.last n)*saEval (cadCastSuccPolynomial (cadTriangularJacobian e eqn)) x-1=_
  rw [cadCastSuccPolynomial_eval]

theorem cadJacobianInversePolynomial_specialize {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):
    parameterPolynomialSpecialize (splitLastPolynomial (cadJacobianInversePolynomial e eqn)) x=
      Polynomial.X*Polynomial.C (saEval (cadTriangularJacobian e eqn) x)-1:=by
  apply Polynomial.funext
  intro t
  rw [splitLastPolynomial_eval,cadJacobianInversePolynomial_eval,concatAmbient_last,parameterBase_concat]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one]

theorem cadJacobianInversePolynomial_degree {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B):
    (cadJacobianInversePolynomial e eqn).totalDegree≤1+n*(2*(B+1)):=by
  unfold cadJacobianInversePolynomial
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_X]
    exact Nat.add_le_add_left ((cadCastSuccPolynomial_degree _).trans (cadTriangularJacobian_degree e eqn hB)) _
  · simp

end
end R604
