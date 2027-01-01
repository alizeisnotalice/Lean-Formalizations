module
public import R604.ActualUnivariateSample
public import Mathlib.Analysis.Polynomial.Sturm

@[expose] public section
namespace R604
open Set Polynomial SignType
noncomputable section

abbrev ScalarSignQueries := List (ℤ×Polynomial ℝ)

def polynomialSignValue (p:Polynomial ℝ)(t:ℝ):ℤ:=
  (sign (p.eval t):SignType)

theorem polynomialSignValue_mul (p q:Polynomial ℝ)(t:ℝ):
    polynomialSignValue (p*q) t=polynomialSignValue p t*polynomialSignValue q t:=by
  simp [polynomialSignValue,sign_mul]

def ScalarSignQueries.eval (Q:ScalarSignQueries)(t:ℝ):ℤ:=
  (Q.map (fun q=>q.1*polynomialSignValue q.2 t)).sum

def constQuery (k:ℤ):ScalarSignQueries:=[(k,1)]

def scaleQueries (k:ℤ)(Q:ScalarSignQueries):ScalarSignQueries:=
  Q.map (fun q=>(k*q.1,q.2))

def mulQueries (a b:ScalarSignQueries):ScalarSignQueries:=
  match a with
  | []=>[]
  | q::qs=>b.map (fun r=>(q.1*r.1,q.2*r.2)) ++ mulQueries qs b

theorem ScalarSignQueries.eval_append (a b:ScalarSignQueries)(t:ℝ):
    ScalarSignQueries.eval (a++b) t=ScalarSignQueries.eval a t+ScalarSignQueries.eval b t:=by
  simp [ScalarSignQueries.eval]

theorem constQuery_eval (k:ℤ)(t:ℝ):ScalarSignQueries.eval (constQuery k) t=k:=by
  simp [constQuery,ScalarSignQueries.eval,polynomialSignValue]

theorem scaleQueries_eval (k:ℤ)(Q:ScalarSignQueries)(t:ℝ):
    ScalarSignQueries.eval (scaleQueries k Q) t=k*ScalarSignQueries.eval Q t:=by
  induction Q with
  | nil=>simp [scaleQueries,ScalarSignQueries.eval]
  | cons q qs ih=>
    simp only [scaleQueries,List.map_cons,ScalarSignQueries.eval,List.sum_cons] at *
    rw [ih,mul_add]
    ring

theorem singleMulQuery_eval (q:ℤ×Polynomial ℝ)(b:ScalarSignQueries)(t:ℝ):
    ScalarSignQueries.eval (b.map (fun r=>(q.1*r.1,q.2*r.2))) t=
      q.1*polynomialSignValue q.2 t*ScalarSignQueries.eval b t:=by
  induction b with
  | nil=>simp [ScalarSignQueries.eval]
  | cons r rs ih=>
    simp only [ScalarSignQueries.eval,List.map_cons,List.sum_cons] at *
    rw [ih,mul_add,polynomialSignValue_mul]
    ring

theorem mulQueries_eval (a b:ScalarSignQueries)(t:ℝ):
    ScalarSignQueries.eval (mulQueries a b) t=
      ScalarSignQueries.eval a t*ScalarSignQueries.eval b t:=by
  induction a with
  | nil=>simp [mulQueries,ScalarSignQueries.eval]
  | cons q qs ih=>
    rw [mulQueries,ScalarSignQueries.eval_append,singleMulQuery_eval,ih]
    simp only [ScalarSignQueries.eval,List.map_cons,List.sum_cons]
    ring

def SAExpr.queryWeight : SAExpr 1→ℤ
  | .truth|.falsity=>1
  | .eqZero _|.gtZero _=>2
  | .neg a=>a.queryWeight
  | .conj a b|.disj a b=>a.queryWeight*b.queryWeight

theorem SAExpr.queryWeight_pos (a:SAExpr 1):0<a.queryWeight:=by
  induction a <;> simp_all [SAExpr.queryWeight] <;> positivity

/-- Exact Boolean sign-indicator expansion into signed polynomial
queries. It is deliberately a direct finite expansion; no
polynomial bound on its number of terms is established here. -/
def SAExpr.finiteSignQueries : SAExpr 1→ScalarSignQueries
  | .truth=>constQuery 1
  | .falsity=>[]
  | .eqZero p=>[(2,1),(-2,mvToUnivariate p*mvToUnivariate p)]
  | .gtZero p=>[(1,mvToUnivariate p),(1,mvToUnivariate p*mvToUnivariate p)]
  | .neg a=>constQuery a.queryWeight ++ scaleQueries (-1) a.finiteSignQueries
  | .conj a b=>mulQueries a.finiteSignQueries b.finiteSignQueries
  | .disj a b=>scaleQueries b.queryWeight a.finiteSignQueries ++
      scaleQueries a.queryWeight b.finiteSignQueries ++
        scaleQueries (-1) (mulQueries a.finiteSignQueries b.finiteSignQueries)

local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem actual_semialgebraic_boolean_sign_expansion (a:SAExpr 1)(t:ℝ):
    ScalarSignQueries.eval a.finiteSignQueries t=
      if a.holds (scalarPoint t) then a.queryWeight else 0:=by
  classical
  induction a with
  | truth=>simp [SAExpr.finiteSignQueries,SAExpr.holds,SAExpr.queryWeight,constQuery_eval]
  | falsity=>simp [SAExpr.finiteSignQueries,SAExpr.holds,SAExpr.queryWeight,ScalarSignQueries.eval]
  | eqZero p=>
    simp only [SAExpr.finiteSignQueries,SAExpr.queryWeight,ScalarSignQueries.eval,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,polynomialSignValue,Polynomial.eval_one,
      Polynomial.eval_mul,sign_mul,SignType.coe_mul]
    change _=(if saEval p (scalarPoint t)=0 then 2 else 0)
    rw [←mvToUnivariate_eval p t]
    rcases lt_trichotomy ((mvToUnivariate p).eval t) 0 with h|h|h <;>
      simp [h,sign_neg,sign_pos,ne_of_lt,ne_of_gt]
  | gtZero p=>
    simp only [SAExpr.finiteSignQueries,SAExpr.queryWeight,ScalarSignQueries.eval,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,polynomialSignValue,Polynomial.eval_mul,
      sign_mul,SignType.coe_mul]
    change _=(if 0<saEval p (scalarPoint t) then 2 else 0)
    rw [←mvToUnivariate_eval p t]
    rcases lt_trichotomy ((mvToUnivariate p).eval t) 0 with h|h|h <;>
      simp [h,sign_neg,sign_pos,not_lt_of_ge,le_of_lt,le_of_eq]
  | neg a ih=>
    rw [SAExpr.finiteSignQueries,ScalarSignQueries.eval_append,constQuery_eval,scaleQueries_eval,ih]
    simp only [SAExpr.holds,SAExpr.queryWeight]
    by_cases h:a.holds (scalarPoint t) <;> simp [h]
  | conj a b ia ib=>
    rw [SAExpr.finiteSignQueries,mulQueries_eval,ia,ib]
    simp only [SAExpr.holds,SAExpr.queryWeight]
    by_cases ha:a.holds (scalarPoint t) <;> by_cases hb:b.holds (scalarPoint t) <;>
      simp [ha,hb]
  | disj a b ia ib=>
    rw [SAExpr.finiteSignQueries,ScalarSignQueries.eval_append,ScalarSignQueries.eval_append,
      scaleQueries_eval,scaleQueries_eval,scaleQueries_eval,mulQueries_eval,ia,ib]
    simp only [SAExpr.holds,SAExpr.queryWeight]
    by_cases ha:a.holds (scalarPoint t) <;> by_cases hb:b.holds (scalarPoint t) <;>
      simp [ha,hb] <;> ring

end
end R604
