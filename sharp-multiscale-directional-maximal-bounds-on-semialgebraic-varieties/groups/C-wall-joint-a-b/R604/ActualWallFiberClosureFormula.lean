module
public import R604.ActualWallAlternativeContinuous

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

abbrev wallCloseN (m n:ℕ):ℕ:=(m+1+n)+1+(1+n)
def wallCloseY (m n:ℕ):Fin ((m+1)+n)→MvPolynomial (Fin (wallCloseN m n)) ℝ:=
  Fin.addCases (Fin.addCases
    (fun i=>MvPolynomial.X (Fin.castAdd (1+n) (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd 1 i)))))
    (fun _=>MvPolynomial.X (Fin.natAdd ((m+1+n)+1) (0:Fin (1+n)))))
    (fun i=>MvPolynomial.X (Fin.natAdd ((m+1+n)+1) (Fin.natAdd 1 i)))

def wallCloseS (m n:ℕ):MvPolynomial (Fin (wallCloseN m n)) ℝ:=
  MvPolynomial.X (Fin.castAdd (1+n) (Fin.castAdd 1 (Fin.castAdd n (Fin.last m))))
def wallCloseV (m n:ℕ)(i:Fin n):MvPolynomial (Fin (wallCloseN m n)) ℝ:=
  MvPolynomial.X (Fin.castAdd (1+n) (Fin.castAdd 1 (Fin.natAdd (m+1) i)))
def wallCloseE (m n:ℕ):MvPolynomial (Fin (wallCloseN m n)) ℝ:=
  MvPolynomial.X (Fin.castAdd (1+n) (Fin.last (m+1+n)))
def wallCloseT (m n:ℕ):MvPolynomial (Fin (wallCloseN m n)) ℝ:=
  MvPolynomial.X (Fin.natAdd ((m+1+n)+1) (0:Fin (1+n)))
def wallCloseW (m n:ℕ)(i:Fin n):MvPolynomial (Fin (wallCloseN m n)) ℝ:=
  MvPolynomial.X (Fin.natAdd ((m+1+n)+1) (Fin.natAdd 1 i))

def wallClosePoint {m n:ℕ}(y:Ambient m)(s:ℝ)(v:Ambient n)(ε t:ℝ)(w:Ambient n):
    Ambient (wallCloseN m n):=
  concatAmbient (concatAmbient (concatAmbient (concatAmbient y (scalarPoint s)) v) (scalarPoint ε)) (concatAmbient (scalarPoint t) w)

theorem wallCloseY_eval {m n:ℕ}(y:Ambient m)(s:ℝ)(v:Ambient n)(ε t:ℝ)(w:Ambient n):
    saPolynomialMap (wallCloseY m n) (wallClosePoint y s v ε t w)=concatAmbient (concatAmbient y (scalarPoint t)) w:=by
  ext i
  induction i using Fin.addCases with
  | left i=>
    induction i using Fin.addCases <;> simp [wallCloseY,wallClosePoint,wallCloseN,MvPolynomial.eval_X,saPolynomialMap,saEval,concatAmbient,scalarPoint]
    exact Fin.addCases_left (0:Fin 1)
  | right i=>simp [wallCloseY,wallClosePoint,wallCloseN,MvPolynomial.eval_X,saPolynomialMap,saEval,concatAmbient]

def wallCloseAbs {N:ℕ}(E P: MvPolynomial (Fin N) ℝ):SAExpr N:=
  .conj (.gtZero (E-P)) (.gtZero (E+P))

theorem wallCloseAbs_exact {N:ℕ}(E P:MvPolynomial (Fin N) ℝ)(x:Ambient N):
    (wallCloseAbs E P).holds x↔|saEval P x|<saEval E x:=by
  change 0<MvPolynomial.eval _ (_-_)∧0<MvPolynomial.eval _ (_+_)↔_
  rw [map_sub,map_add]
  change 0<saEval E x-saEval P x∧0<saEval E x+saEval P x↔_
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem wallCloseAbs_bound {N:ℕ}(E P:MvPolynomial (Fin N) ℝ)(hE:E.totalDegree≤1)(hP:P.totalDegree≤1):
    (wallCloseAbs E P).size≤3∧(wallCloseAbs E P).degree≤3:=by
  exact ⟨by rfl,(max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le hE hP))
    ((MvPolynomial.totalDegree_add _ _).trans (max_le hE hP))).trans (by norm_num)⟩

def wallCloseMatrix {m n:ℕ}(A:SAExpr ((m+1)+n)):SAExpr (wallCloseN m n):=
  .conj (A.subst (wallCloseY m n)) (.conj
    (wallCloseAbs (wallCloseE m n) (wallCloseT m n-wallCloseS m n))
    (SAExpr.fixedAll (fun i=>wallCloseAbs (wallCloseE m n) (wallCloseW m n i-wallCloseV m n i))))

theorem wallCloseMatrix_bound {m n D:ℕ}(A:SAExpr ((m+1)+n))(hS:A.size≤D)(hD:A.degree≤D):
    (wallCloseMatrix A).size≤D+6+4*n∧(wallCloseMatrix A).degree≤D+6+4*n:=by
  have hY:∀i,(wallCloseY m n i).totalDegree≤1:=by
    intro i;induction i using Fin.addCases with
    | left i=>induction i using Fin.addCases <;> simp [wallCloseY,wallCloseN,MvPolynomial.totalDegree_X]
    | right i=>simp [wallCloseY,wallCloseN,MvPolynomial.totalDegree_X]
  have hA:=SAExpr.subst_degree _ hY A
  have hE:(wallCloseE m n).totalDegree≤1:=by simp [wallCloseE,wallCloseN,MvPolynomial.totalDegree_X]
  have hT:(wallCloseT m n-wallCloseS m n).totalDegree≤1:=
    (MvPolynomial.totalDegree_sub _ _).trans (by simp [wallCloseT,wallCloseS,wallCloseN,MvPolynomial.totalDegree_X])
  have hW:∀i,(wallCloseW m n i-wallCloseV m n i).totalDegree≤1:=fun i=>
    (MvPolynomial.totalDegree_sub _ _).trans (by simp [wallCloseW,wallCloseV,wallCloseN,MvPolynomial.totalDegree_X])
  have H:=wallCloseAbs_bound _ _ hE hT
  have H':=SAExpr.fixedAll_bound (D:=3) (fun i=>wallCloseAbs (wallCloseE m n) (wallCloseW m n i-wallCloseV m n i))
    (fun i=>wallCloseAbs_bound _ _ hE (hW i))
  simp only [wallCloseMatrix,SAExpr.size,SAExpr.subst_size,SAExpr.degree,max_le_iff,Nat.mul_one,Fintype.card_fin] at *
  omega

theorem wallCloseMatrix_exact {m n:ℕ}(A:SAExpr ((m+1)+n))
    (y:Ambient m)(s:ℝ)(v:Ambient n)(ε t:ℝ)(w:Ambient n):
    (wallCloseMatrix A).holds (wallClosePoint y s v ε t w)↔
      A.holds (concatAmbient (concatAmbient y (scalarPoint t)) w)∧
        |t-s|<ε∧∀i:Fin n,|w i-v i|<ε:=by
  have hE:saEval (wallCloseE m n) (wallClosePoint y s v ε t w)=ε:=by
    simp [wallCloseE,wallClosePoint,wallCloseN,MvPolynomial.eval_X,saEval,concatAmbient,scalarPoint]
    exact Fin.addCases_right (0:Fin 1)
  have hT:saEval (wallCloseT m n-wallCloseS m n) (wallClosePoint y s v ε t w)=t-s:=by
    simp [wallCloseT,wallCloseS,wallClosePoint,wallCloseN,MvPolynomial.eval_X,saEval,concatAmbient,scalarPoint]
    rw [show (0:Fin (1+n))=Fin.castAdd n (0:Fin 1) by rfl,Fin.addCases_left,
      show Fin.last m=Fin.natAdd m (0:Fin 1) by rfl,Fin.addCases_right]
  have hW:∀i,saEval (wallCloseW m n i-wallCloseV m n i) (wallClosePoint y s v ε t w)=w i-v i:=by
    intro i;simp [wallCloseW,wallCloseV,wallClosePoint,wallCloseN,MvPolynomial.eval_X,saEval,concatAmbient]
  simp [wallCloseMatrix,SAExpr.holds,SAExpr.subst_holds,wallCloseY_eval,wallCloseAbs_exact,SAExpr.fixedAll_exact,hE,hT,hW]

end
end R604
