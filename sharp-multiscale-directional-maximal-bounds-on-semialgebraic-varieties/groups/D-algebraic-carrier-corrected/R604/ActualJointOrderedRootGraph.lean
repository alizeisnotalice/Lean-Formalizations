module
public import R604.ActualQualitativeBlockQE

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

def liftParameterCoeff {n:ℕ}:MvPolynomial (Fin n) ℝ→+*MvPolynomial (Fin (n+1)) ℝ:=
  (MvPolynomial.rename (Fin.castAdd 1)).toRingHom

def liftParameterPoly {n:ℕ}(p:ParameterPolynomial n):ParameterPolynomial (n+1):=
  p.map liftParameterCoeff

theorem liftParameterPoly_specialize {n:ℕ}(p:ParameterPolynomial n)(y:Ambient n)(t:ℝ):
    parameterPolynomialSpecialize (liftParameterPoly p) (concatAmbient y (scalarPoint t))=
      parameterPolynomialSpecialize p y:=by
  ext i
  simp only [parameterPolynomialSpecialize,liftParameterPoly,Polynomial.coeff_map]
  exact liftParameterPolynomial_eval _ y t

def parameterJointEvaluation {n:ℕ}(p:ParameterPolynomial n):MvPolynomial (Fin (n+1)) ℝ:=
  p.eval₂ liftParameterCoeff (MvPolynomial.X (Fin.last n))

theorem parameterJointEvaluation_exact {n:ℕ}(p:ParameterPolynomial n)(y:Ambient n)(t:ℝ):
    saEval (parameterJointEvaluation p) (concatAmbient y (scalarPoint t))=
      (parameterPolynomialSpecialize p y).eval t:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    simp [parameterJointEvaluation,parameterPolynomialSpecialize,saEval,Polynomial.eval₂_add,
      Polynomial.eval_add,Polynomial.map_add] at hp hq ⊢
    rw [hp,hq]
  | monomial k a=>
    simp only [parameterJointEvaluation,Polynomial.eval₂_monomial,saEval,map_mul,map_pow,
      parameterPolynomialSpecialize,Polynomial.map_monomial,Polynomial.eval_monomial]
    change saEval (liftParameterCoeff a) (concatAmbient y (scalarPoint t))*saEval (.X (Fin.last n)) (concatAmbient y (scalarPoint t))^k=saEval a y*t^k
    rw [show saEval (liftParameterCoeff a) (concatAmbient y (scalarPoint t))=saEval a y from liftParameterPolynomial_eval a y t,lastPolynomial_eval]

def parameterRankQueries (n:ℕ):ParameterSignQueries (n+1):=
  let q:ParameterPolynomial (n+1):=Polynomial.C (MvPolynomial.X (Fin.last n))-Polynomial.X
  [(1,q),(1,q*q)]

theorem parameterRankQueries_specialize (n:ℕ)(y:Ambient n)(t:ℝ):
    specializeSignQueries (parameterRankQueries n) (concatAmbient y (scalarPoint t))=rootRankQueries t:=by
  simp [parameterRankQueries,specializeSignQueries,parameterPolynomialSpecialize,rootRankQueries,
    Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,MvPolynomial.eval_X,
    concatAmbient,scalarPoint,show Fin.last n=Fin.natAdd n (0:Fin 1) from rfl]

def parameterQueryEqualsExpr {n:ℕ}(p:ParameterPolynomial n)(L:ParameterSignQueries n)(k:ℤ):SAExpr n:=
  SAExpr.orList (((parameterQueryBranches p L).filter (fun b=>b.2=k)).map Prod.fst)

theorem parameterQueryEqualsExpr_exact {n:ℕ}(p:ParameterPolynomial n)(L:ParameterSignQueries n)(k:ℤ)
    (x:Ambient n):
    (parameterQueryEqualsExpr p L k).holds x↔
      queryRootCount (parameterPolynomialSpecialize p x) (specializeSignQueries L x)=k:=by
  simp only [parameterQueryEqualsExpr,SAExpr.orList_exact,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨b,⟨hb,hk⟩,rfl⟩,hx⟩
    exact (parameterQueryBranches_sound p L x b hb hx).symm.trans hk
  · intro h
    obtain ⟨b,hb,hx,he⟩:=parameterQueryBranches_complete p L x
    exact ⟨_,⟨b,⟨hb,he.trans h⟩,rfl⟩,hx⟩

def jointOrderedRootExpr {n:ℕ}(p:ParameterPolynomial n)(k:ℕ):SAExpr (n+1):=
  .conj (.neg (parameterPolynomialZeroExpr (liftParameterPoly p)))
    (.conj (.eqZero (parameterJointEvaluation p))
      (parameterQueryEqualsExpr (liftParameterPoly p) (parameterRankQueries n) (2*(k:ℤ))))

theorem actual_joint_ordered_root_expr {n:ℕ}(p:ParameterPolynomial n)(k:ℕ)(y:Ambient n)(t:ℝ):
    (jointOrderedRootExpr p k).holds (concatAmbient y (scalarPoint t))↔
      t∈(parameterPolynomialSpecialize p y).roots.toFinset∧
      lowerRootRank (parameterPolynomialSpecialize p y) t=k:=by
  change (¬(parameterPolynomialZeroExpr (liftParameterPoly p)).holds _)∧
    saEval (parameterJointEvaluation p) (concatAmbient y (scalarPoint t))=0∧
    (parameterQueryEqualsExpr _ _ _).holds _↔_
  rw [parameterPolynomialZeroExpr_exact,liftParameterPoly_specialize,parameterJointEvaluation_exact,
    parameterQueryEqualsExpr_exact,liftParameterPoly_specialize,parameterRankQueries_specialize,
    ←sturmBooleanCount_eq,sturmRootRank_exact]
  let P:=parameterPolynomialSpecialize p y
  constructor
  · rintro ⟨hn,hr,hk⟩
    exact ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hr),by omega⟩
  · rintro ⟨ht,hk⟩
    have hn:P≠0:=by intro h;simpa [P,h] using ht
    exact ⟨hn,(Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp ht),by rw [hk]⟩

theorem actual_joint_ordered_root_graph {n:ℕ}(p:ParameterPolynomial n)(k:ℕ):
    lastCoordinateGraph (jointOrderedRootExpr p k).denotation:=by
  intro z hz w hw hBase
  let y:=parameterBase z
  have hY:y=parameterBase w:=by ext i;exact hBase i
  let t:=z (Fin.last n)
  let u:=w (Fin.last n)
  have hZ:concatAmbient y (scalarPoint t)=z:=parameterBase_last_concat z
  have hW:concatAmbient y (scalarPoint u)=w:=by rw [hY];exact parameterBase_last_concat w
  rw [←hZ] at hz
  rw [←hW] at hw
  have ht:=(actual_joint_ordered_root_expr p k y t).mp hz
  have hu:=(actual_joint_ordered_root_expr p k y u).mp hw
  have he:=actual_sturm_root_rank_graph (parameterPolynomialSpecialize p y) k t u ht.1 hu.1
    (by rw [sturmRootRank_exact,ht.2]) (by rw [sturmRootRank_exact,hu.2])
  rw [←hZ,←hW,he]

end
end R604
