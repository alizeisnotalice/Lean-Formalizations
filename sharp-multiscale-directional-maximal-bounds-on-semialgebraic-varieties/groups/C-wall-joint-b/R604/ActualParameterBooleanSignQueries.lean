module
public import R604.ActualParameterizedCutBranches

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

abbrev ParameterSignQueries (n:ℕ):=List (ℤ×ParameterPolynomial n)

def specializeSignQueries {n:ℕ}(L:ParameterSignQueries n)(y:Ambient n):ScalarSignQueries:=
  L.map (fun q=>(q.1,parameterPolynomialSpecialize q.2 y))

def parameterScaleQueries {n:ℕ}(k:ℤ)(L:ParameterSignQueries n):ParameterSignQueries n:=
  L.map (fun q=>(k*q.1,q.2))

def parameterMulQueries {n:ℕ}(A B:ParameterSignQueries n):ParameterSignQueries n:=
  match A with
  | []=>[]
  | a::as=>B.map (fun b=>(a.1*b.1,a.2*b.2))++parameterMulQueries as B

theorem specializeSignQueries_append {n:ℕ}(A B:ParameterSignQueries n)(y:Ambient n):
    specializeSignQueries (A++B) y=specializeSignQueries A y++specializeSignQueries B y:=by
  simp [specializeSignQueries]

theorem specializeSignQueries_scale {n:ℕ}(k:ℤ)(A:ParameterSignQueries n)(y:Ambient n):
    specializeSignQueries (parameterScaleQueries k A) y=scaleQueries k (specializeSignQueries A y):=by
  simp [specializeSignQueries,parameterScaleQueries,scaleQueries,List.map_map,Function.comp_def]

theorem specializeSignQueries_mul {n:ℕ}(A B:ParameterSignQueries n)(y:Ambient n):
    specializeSignQueries (parameterMulQueries A B) y=mulQueries (specializeSignQueries A y) (specializeSignQueries B y):=by
  induction A with
  | nil=>rfl
  | cons a as ih=>
    simp [parameterMulQueries,specializeSignQueries,mulQueries,List.map_map,Function.comp_def,
      parameterPolynomialSpecialize,Polynomial.map_mul] at ih ⊢
    rw [ih]

def parameterQueryWeight {n:ℕ}:SAExpr n→ℤ
  | .truth|.falsity=>1
  | .eqZero _|.gtZero _=>2
  | .neg a=>parameterQueryWeight a
  | .conj a b|.disj a b=>parameterQueryWeight a*parameterQueryWeight b

theorem parameterQueryWeight_specialize {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    parameterQueryWeight a=(trueFiberExpr a y).queryWeight:=by
  induction a <;> simp_all [parameterQueryWeight,trueFiberExpr,SAExpr.subst,SAExpr.queryWeight]

def parameterFiniteSignQueries {n:ℕ}:SAExpr (n+1)→ParameterSignQueries n
  | .truth=>[(1,1)]
  | .falsity=>[]
  | .eqZero p=>[(2,1),(-2,splitLastPolynomial p*splitLastPolynomial p)]
  | .gtZero p=>[(1,splitLastPolynomial p),(1,splitLastPolynomial p*splitLastPolynomial p)]
  | .neg a=>[(parameterQueryWeight a,1)]++parameterScaleQueries (-1) (parameterFiniteSignQueries a)
  | .conj a b=>parameterMulQueries (parameterFiniteSignQueries a) (parameterFiniteSignQueries b)
  | .disj a b=>parameterScaleQueries (parameterQueryWeight b) (parameterFiniteSignQueries a) ++
      parameterScaleQueries (parameterQueryWeight a) (parameterFiniteSignQueries b) ++
      parameterScaleQueries (-1) (parameterMulQueries (parameterFiniteSignQueries a) (parameterFiniteSignQueries b))

theorem parameterFiniteSignQueries_specialize {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    specializeSignQueries (parameterFiniteSignQueries a) y=(trueFiberExpr a y).finiteSignQueries:=by
  induction a with
  | truth=>simp [parameterFiniteSignQueries,specializeSignQueries,parameterPolynomialSpecialize,
      trueFiberExpr,SAExpr.subst,SAExpr.finiteSignQueries,constQuery]
  | falsity=>rfl
  | eqZero p|gtZero p=>
    have hs:=splitLastPolynomial_specialization p y
    unfold parameterPolynomialSpecialize at hs
    simp [parameterFiniteSignQueries,trueFiberExpr,SAExpr.subst,SAExpr.finiteSignQueries,
      specializeSignQueries,parameterPolynomialSpecialize,Polynomial.map_mul,
      hs]
  | neg a ih=>
    rw [parameterFiniteSignQueries,specializeSignQueries_append,specializeSignQueries_scale,ih,
      parameterQueryWeight_specialize a y]
    simp [trueFiberExpr,SAExpr.subst,SAExpr.finiteSignQueries,specializeSignQueries,
      parameterPolynomialSpecialize,constQuery]
  | conj a b ia ib=>
    rw [parameterFiniteSignQueries,specializeSignQueries_mul,ia,ib]
    rfl
  | disj a b ia ib=>
    simp only [parameterFiniteSignQueries,specializeSignQueries_append,specializeSignQueries_scale,
      specializeSignQueries_mul,ia,ib]
    rw [parameterQueryWeight_specialize a y,parameterQueryWeight_specialize b y]
    rfl

end
end R604
