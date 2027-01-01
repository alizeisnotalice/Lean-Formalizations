module
public import R604.ActualCADStackConnected

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section

def cadLiftBaseExpr {n:ℕ}(A:SAExpr n):SAExpr (n+1):=
  A.subst (fun i=>MvPolynomial.X i.castSucc)

theorem cadLiftBaseExpr_size {n:ℕ}(A:SAExpr n):(cadLiftBaseExpr A).size=A.size:=
  SAExpr.subst_size _ _

theorem cadLiftBaseExpr_degree {n:ℕ}(A:SAExpr n):(cadLiftBaseExpr A).degree≤A.degree:=by
  simpa [cadLiftBaseExpr] using
    SAExpr.subst_degree (fun i:Fin n=>MvPolynomial.X (R:=ℝ) i.castSucc)
      (L:=1) (by intro i;simp) A

theorem cadLiftBaseExpr_holds {n:ℕ}(A:SAExpr n)(z:Ambient (n+1)):
    (cadLiftBaseExpr A).holds z↔A.holds (parameterBase z):=by
  rw [cadLiftBaseExpr,SAExpr.subst_holds]
  have H:saPolynomialMap (fun i:Fin n=>MvPolynomial.X (R:=ℝ) i.castSucc) z=parameterBase z:=by
    ext i
    simp [saPolynomialMap,saEval,parameterBase]
  rw [H]

theorem cadParameterBase_concat {n:ℕ}(y:Ambient n)(t:ℝ):
    parameterBase (concatAmbient y (scalarPoint t))=y:=by
  ext i
  simp [parameterBase,concatAmbient,show i.castSucc=Fin.castAdd 1 i from rfl]

def cadLiftStackFormula {n s D:ℕ}(A:SAExpr n)
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n)(k:ℕ)(b:Bool):SAExpr (n+1):=
  .conj (cadLiftBaseExpr A) (cadThomStackFormula (D:=D) F x k b)

theorem cadLiftStackFormula_bound {n s D:ℕ}(A:SAExpr n)
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (x:Ambient n)(k:ℕ)(b:Bool):
    (cadLiftStackFormula (D:=D) A F x k b).size≤A.size+2+s*(D+1)*(2*D+2)∧
    (cadLiftStackFormula (D:=D) A F x k b).degree≤max A.degree (2*D+1):=by
  have H:=cadThomStackFormula_bound F hF x k b
  simp only [cadLiftStackFormula,SAExpr.size,SAExpr.degree,cadLiftBaseExpr_size]
  exact ⟨by omega,max_le_max (cadLiftBaseExpr_degree A) H.2⟩

theorem cadLiftStackFormula_exact {n s D N:ℕ}(A:SAExpr n)
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (hC:∀x∈A.denotation,∀y∈A.denotation,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:A.denotation,(cadRealRootUnion (D:=D) F x.val).card=N)
    (hCon:IsPreconnected A.denotation)
    (x:A.denotation)(k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b):
    (cadLiftStackFormula (D:=D) A F x.val k b).denotation=
      cadStackSet (D:=D) F A.denotation k b:=by
  ext z
  constructor
  · intro hz
    change (cadLiftBaseExpr A).holds z∧_ at hz
    have hB:= (cadLiftBaseExpr_holds A z).mp hz.1
    let y:A.denotation:=⟨parameterBase z,hB⟩
    let t:=z (Fin.last n)
    have H:concatAmbient y.val (scalarPoint t)=z:=parameterBase_last_concat z
    have ht:=hz.2
    rw [←H] at ht
    have hh:=(cadThomStackFormula_exact F hF A.denotation hC hN hCon x y k b hk t).mp ht
    exact Set.mem_iUnion.mpr ⟨y,t,hh,H⟩
  · intro hz
    obtain ⟨y,hy⟩:=Set.mem_iUnion.mp hz
    obtain ⟨t,ht,rfl⟩:=hy
    change (cadLiftBaseExpr A).holds _∧_
    refine ⟨(cadLiftBaseExpr_holds A _).mpr ?_,?_⟩
    · rw [cadParameterBase_concat]
      exact y.property
    · exact (cadThomStackFormula_exact F hF A.denotation hC hN hCon x y k b hk t).mpr ht

theorem cadLiftStackFormula_projection {n s D N:ℕ}(A:SAExpr n)
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (hC:∀x∈A.denotation,∀y∈A.denotation,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:A.denotation,(cadRealRootUnion (D:=D) F x.val).card=N)
    (hCon:IsPreconnected A.denotation)
    (x:A.denotation)(k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b)(y:Ambient n):
    (∃t:ℝ,(cadLiftStackFormula (D:=D) A F x.val k b).holds
      (concatAmbient y (scalarPoint t)))↔A.holds y:=by
  constructor
  · rintro ⟨t,ht⟩
    change (cadLiftBaseExpr A).holds _ ∧ _ at ht
    simpa [cadParameterBase_concat] using (cadLiftBaseExpr_holds A _).mp ht.1
  · intro hy
    let yy:A.denotation:=⟨y,hy⟩
    refine ⟨cadStackSample (D:=D) F k b y,?_⟩
    change (cadLiftBaseExpr A).holds _∧_
    refine ⟨(cadLiftBaseExpr_holds A _).mpr (by rw [cadParameterBase_concat];exact hy),?_⟩
    exact (cadThomStackFormula_exact F hF A.denotation hC hN hCon x yy k b hk _).mpr
      (cadFiberStackSet_sample_mem _ k b (by rw [hN yy];exact hk))

/-- The real stack lift is sign-invariant for every original polynomial,
not just for the projection or the sample. -/
theorem cadLiftStackFormula_sign_invariant {n s D N:ℕ}(A:SAExpr n)
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (hC:∀x∈A.denotation,∀y∈A.denotation,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:A.denotation,(cadRealRootUnion (D:=D) F x.val).card=N)
    (hCon:IsPreconnected A.denotation)
    (x:A.denotation)(k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b)
    (i:Fin s){z w:Ambient (n+1)}
    (hz:(cadLiftStackFormula (D:=D) A F x.val k b).holds z)
    (hw:(cadLiftStackFormula (D:=D) A F x.val k b).holds w):
    sameRealSign (saEval (F i) z) (saEval (F i) w):=by
  change z∈(cadLiftStackFormula (D:=D) A F x.val k b).denotation at hz
  change w∈(cadLiftStackFormula (D:=D) A F x.val k b).denotation at hw
  rw [cadLiftStackFormula_exact A F hF hC hN hCon x k b hk] at hz hw
  obtain ⟨z',hz'⟩:=Set.mem_iUnion.mp hz
  obtain ⟨t,ht,rfl⟩:=hz'
  obtain ⟨w',hw'⟩:=Set.mem_iUnion.mp hw
  obtain ⟨v,hv,rfl⟩:=hw'
  let j:CADDerivativeIndex s D:=(i,⟨0,Nat.zero_lt_succ _⟩)
  have hEq:∀y:Ambient n,∀r:ℝ,
      (cadSpecializedRealPolynomial F j y).eval r=saEval (F i) (concatAmbient y (scalarPoint r)):=by
    intro y r
    rw [cadSpecializedRealPolynomial_iterated_derivative]
    simp only [j,Fin.val_mk,Function.iterate_zero,Function.id_def]
    exact splitLastPolynomial_eval _ _ _
  rw [←hEq,←hEq]
  have hS:=cadStackSample_same_sign F hF A.denotation hC hN hCon k b hk j z' w'
  have hzS:=cadFiberStackSet_sample_mem (cadRealRootUnion (D:=D) F z'.val) k b
    (by rw [hN z'];exact hk)
  have hwS:=cadFiberStackSet_sample_mem (cadRealRootUnion (D:=D) F w'.val) k b
    (by rw [hN w'];exact hk)
  have hLabel:∀T:Finset ℝ,∀r∈cadFiberStackSet T k b,∀v∈cadFiberStackSet T k b,cutLabel T r=cutLabel T v:=by
    intro T r hr v hv
    exact Prod.ext (Fin.ext (hr.1.trans hv.1.symm)) (hr.2.trans hv.2.symm)
  have hZ:=cad_same_fiberLabel_same_sign F z'.val j t _ (hLabel _ _ ht _ hzS)
  have hW:=cad_same_fiberLabel_same_sign F w'.val j _ v (hLabel _ _ hwS _ hv)
  exact ⟨hZ.1.trans (hS.1.trans hW.1),hZ.2.trans (hS.2.trans hW.2)⟩

end
end R604
