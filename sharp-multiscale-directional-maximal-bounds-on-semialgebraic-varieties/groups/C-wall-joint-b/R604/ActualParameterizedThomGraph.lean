module
public import R604.ActualParameterizedThomPolynomials
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

inductive ThomSign
  | zero
  | positive
  | negative

def thomSignAtom {n:ℕ}(p:MvPolynomial (Fin n) ℝ):ThomSign→SAExpr n
  | .zero=>.eqZero p
  | .positive=>.gtZero p
  | .negative=>.gtZero (-p)

theorem thomSignAtom_size {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(s:ThomSign):
    (thomSignAtom p s).size=1:=by cases s <;> rfl

theorem thomSignAtom_degree {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(s:ThomSign):
    (thomSignAtom p s).degree=p.totalDegree:=by
  cases s <;> simp [thomSignAtom,SAExpr.degree]

theorem thomSignAtom_same {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(s:ThomSign){x y:Ambient n}
    (hx:(thomSignAtom p s).holds x)(hy:(thomSignAtom p s).holds y):
    sameRealSign (saEval p x) (saEval p y):=by
  cases s with
  | zero=>
    change saEval p x=0 at hx
    change saEval p y=0 at hy
    simp [sameRealSign,hx,hy]
  | positive=>
    change 0<saEval p x at hx
    change 0<saEval p y at hy
    exact ⟨iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge hy.le),iff_of_true hx hy⟩
  | negative=>
    change 0<saEval (-p) x at hx
    change 0<saEval (-p) y at hy
    simp [saEval] at hx hy
    exact ⟨iff_of_true hx hy,iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge hy.le)⟩

def parameterThomPattern {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (s:ℕ→ThomSign):ℕ→SAExpr (n+1)
  | 0=>.truth
  | k+1=>.conj (thomSignAtom (parameterDerivativePolynomial A k) (s k)) (parameterThomPattern A s k)

theorem parameterThomPattern_size {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (s:ℕ→ThomSign)(k:ℕ):(parameterThomPattern A s k).size=1+2*k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [parameterThomPattern,SAExpr.size,thomSignAtom_size,ih];omega

theorem parameterThomPattern_degree {n M L:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (hA:∀j,(A j).totalDegree≤L)(s:ℕ→ThomSign)(k:ℕ):
    (parameterThomPattern A s k).degree≤L+M:=by
  induction k with
  | zero=>simp [parameterThomPattern,SAExpr.degree]
  | succ k ih=>
    simp only [parameterThomPattern,SAExpr.degree,max_le_iff,thomSignAtom_degree]
    exact ⟨parameterDerivativePolynomial_degree A hA k,ih⟩

theorem parameterThomPattern_all {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (s:ℕ→ThomSign)(k:ℕ)(z:Ambient (n+1)):
    (parameterThomPattern A s k).holds z ↔
      ∀i<k,(thomSignAtom (parameterDerivativePolynomial A i) (s i)).holds z:=by
  induction k with
  | zero=>simp [parameterThomPattern,SAExpr.holds]
  | succ k ih=>
    rw [parameterThomPattern,SAExpr.holds,ih]
    constructor
    · rintro ⟨h,hs⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · exact hs i hlt
      · exact h
    · intro h
      exact ⟨h _ (Nat.lt_succ_self _),fun i hi=>h i (hi.trans (Nat.lt_succ_self _))⟩

def parameterCoefficientSquare {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ):
    MvPolynomial (Fin (n+1)) ℝ:=∑j:Fin (M+1),(liftParameterPolynomial (A j))^2

theorem parameterCoefficientSquare_degree {n M L:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (hA:∀j,(A j).totalDegree≤L):(parameterCoefficientSquare A).totalDegree≤2*L:=by
  unfold parameterCoefficientSquare
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  apply (MvPolynomial.totalDegree_pow _ _).trans
  exact Nat.mul_le_mul_left 2 ((MvPolynomial.totalDegree_rename_le _ _).trans (hA j))

theorem parameterPolynomial_coeff {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (y:Ambient n)(j:Fin (M+1)):(parameterPolynomial A y).coeff j.val=saEval (A j) y:=by
  unfold parameterPolynomial
  rw [Polynomial.finsetSum_coeff]
  simp [Fin.val_inj]

theorem parameterCoefficientSquare_nonzero_imp {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (y:Ambient n)(t:ℝ)(h:saEval (parameterCoefficientSquare A) (concatAmbient y (scalarPoint t))≠0):
    parameterPolynomial A y≠0:=by
  intro hp
  apply h
  have hi:∀j,saEval (A j) y=0:=by
    intro j
    rw [←parameterPolynomial_coeff A y j,hp,Polynomial.coeff_zero]
  unfold parameterCoefficientSquare saEval
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_pow]
  change (saEval (liftParameterPolynomial (A j)) (concatAmbient y (scalarPoint t)))^2=0
  rw [liftParameterPolynomial_eval,hi]
  norm_num

def parameterThomRootExpr {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (s:ℕ→ThomSign):SAExpr (n+1):=
  .conj (.neg (.eqZero (parameterCoefficientSquare A))) (
    .conj (.eqZero (parameterDerivativePolynomial A 0)) (parameterThomPattern A s (M+1)))

theorem parameterThomRootExpr_complexity {n M L:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (hA:∀j,(A j).totalDegree≤L)(s:ℕ→ThomSign):
    SemialgebraicComplexity (max (2*M+8) (max (2*L) (L+M))) (parameterThomRootExpr A s).denotation:=by
  refine ⟨_,?_,?_,rfl⟩
  · apply le_trans _ (le_max_left _ _)
    simp [parameterThomRootExpr,SAExpr.size,parameterThomPattern_size]
    omega
  · apply le_trans _ (le_max_right _ _)
    simp only [parameterThomRootExpr,SAExpr.degree,max_le_iff]
    exact ⟨(parameterCoefficientSquare_degree A hA).trans (le_max_left _ _),
      (parameterDerivativePolynomial_degree A hA 0).trans (le_max_right _ _),
      (parameterThomPattern_degree A hA s (M+1)).trans (le_max_right _ _)⟩

def parameterBase {n:ℕ}(z:Ambient (n+1)):Ambient n:=
  WithLp.toLp 2 (fun i=>z i.castSucc)

theorem parameterBase_last_concat {n:ℕ}(z:Ambient (n+1)):
    concatAmbient (parameterBase z) (scalarPoint (z (Fin.last n)))=z:=by
  ext i
  induction i using Fin.lastCases with
  | last=>simp [concatAmbient,scalarPoint,parameterBase,
    show Fin.last n=Fin.natAdd n (0:Fin 1) from rfl]
  | cast i=>
    have H:i.castSucc=Fin.castAdd 1 i:=rfl
    simp [concatAmbient,scalarPoint,parameterBase,H]

/-- Fixed Thom code selects at most one genuine real root in every
actual parameter fiber, even multiple roots, with an explicit
quantifier-free polynomial description and nonzero-specialization
guard. No jointly enumerated root roster is assumed. -/
theorem actual_parameterized_thom_root_graph {n M:ℕ}
    (A:Fin (M+1)→MvPolynomial (Fin n) ℝ)(s:ℕ→ThomSign):
    lastCoordinateGraph (parameterThomRootExpr A s).denotation:=by
  intro z hz w hw hBase
  let y:=parameterBase z
  have hY:y=parameterBase w:=by
    ext i
    exact hBase i
  let t:=z (Fin.last n)
  let u:=w (Fin.last n)
  have hZ:concatAmbient y (scalarPoint t)=z:=parameterBase_last_concat z
  have hW:concatAmbient y (scalarPoint u)=w:=by rw [hY];exact parameterBase_last_concat w
  rw [←hZ] at hz
  rw [←hW] at hw
  change saEval (parameterCoefficientSquare A) (concatAmbient y (scalarPoint t))≠0∧
    saEval (parameterDerivativePolynomial A 0) (concatAmbient y (scalarPoint t))=0∧
    (parameterThomPattern A s (M+1)).holds (concatAmbient y (scalarPoint t)) at hz
  change saEval (parameterCoefficientSquare A) (concatAmbient y (scalarPoint u))≠0∧
    saEval (parameterDerivativePolynomial A 0) (concatAmbient y (scalarPoint u))=0∧
    (parameterThomPattern A s (M+1)).holds (concatAmbient y (scalarPoint u)) at hw
  have hP:=parameterCoefficientSquare_nonzero_imp A y t hz.1
  have ht:(parameterPolynomial A y).eval t=0:=by
    simpa only [parameterDerivativePolynomial_eval,Function.iterate_zero,Function.id_def] using hz.2.1
  have hu:(parameterPolynomial A y).eval u=0:=by
    simpa only [parameterDerivativePolynomial_eval,Function.iterate_zero,Function.id_def] using hw.2.1
  have hS:∀i≤M,sameRealSign ((Polynomial.derivative^[i] (parameterPolynomial A y)).eval t)
      ((Polynomial.derivative^[i] (parameterPolynomial A y)).eval u):=by
    intro i hi
    have Ha:=(parameterThomPattern_all A s (M+1) _).mp hz.2.2 i (Nat.lt_succ_of_le hi)
    have Hb:=(parameterThomPattern_all A s (M+1) _).mp hw.2.2 i (Nat.lt_succ_of_le hi)
    simpa only [parameterDerivativePolynomial_eval] using thomSignAtom_same _ _ Ha Hb
  have he:=actual_polynomial_thom_root_unique hP (parameterPolynomial_degree A y) ht hu hS
  rw [←hZ,←hW,he]

end
end R604
