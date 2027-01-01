module
public import R604.ActualRationalSignExpressions

@[expose] public section
namespace R604
open Set MvPolynomial SignType
noncomputable section

def ParameterRational.signExpr {n:ℕ}(r:ParameterRational n)(s:ThomSign):SAExpr n:=
  .conj r.validExpr (thomSignAtom (r.num*r.den) s)

def thomSignValue (s:ThomSign):SignType:=
  match s with | .zero=>0 | .positive=>1 | .negative=>-1

theorem ParameterRational.signExpr_exact {n:ℕ}(r:ParameterRational n)(s:ThomSign)(x:Ambient n):
    (r.signExpr s).holds x↔r.valid x∧sign (r.value x)=thomSignValue s:=by
  have hmul:saEval (r.num*r.den) x=saEval r.num x*saEval r.den x:=map_mul _ _ _
  have hneg:saEval (-(r.num*r.den)) x= -(saEval r.num x*saEval r.den x):=by
    rw [show saEval (-(r.num*r.den)) x= -saEval (r.num*r.den) x from map_neg _ _,hmul]
  cases s with
  | zero=>
    change r.valid x∧saEval (r.num*r.den) x=0↔_
    rw [hmul]
    simp only [thomSignValue,sign_eq_zero_iff,ParameterRational.valid,ParameterRational.value,mul_eq_zero,div_eq_zero_iff]
  | positive=>
    change r.valid x∧0<saEval (r.num*r.den) x↔_
    rw [hmul]
    simp [thomSignValue,sign_eq_one_iff,ParameterRational.value,div_pos_iff,mul_pos_iff]
  | negative=>
    change r.valid x∧0<saEval (-(r.num*r.den)) x↔_
    rw [hneg]
    simp [thomSignValue,sign_eq_neg_one_iff,ParameterRational.value,div_neg_iff,mul_neg_iff]

theorem ParameterRational.signExpr_size {n:ℕ}(r:ParameterRational n)(s:ThomSign):
    (r.signExpr s).size=4:=by
  simp [ParameterRational.signExpr,ParameterRational.validExpr,SAExpr.size,thomSignAtom_size]

theorem ParameterRational.signExpr_degree {n D:ℕ}(r:ParameterRational n)(s:ThomSign)
    (hn:r.num.totalDegree≤D)(hd:r.den.totalDegree≤D):
    (r.signExpr s).degree≤2*D:=by
  simp only [ParameterRational.signExpr,ParameterRational.validExpr,SAExpr.degree,thomSignAtom_degree,max_le_iff]
  exact ⟨by omega,(MvPolynomial.totalDegree_mul r.num r.den).trans (by omega)⟩

def rationalSignCell {n:ℕ}(F:List (ParameterRational n×ThomSign)):SAExpr n:=
  match F with
  | []=>.truth
  | (r,s)::xs=>.conj (r.signExpr s) (rationalSignCell xs)

theorem rationalSignCell_exact {n:ℕ}(F:List (ParameterRational n×ThomSign))(x:Ambient n):
    (rationalSignCell F).holds x↔∀q∈F,q.1.valid x∧sign (q.1.value x)=thomSignValue q.2:=by
  induction F with
  | nil=>simp [rationalSignCell,SAExpr.holds]
  | cons q qs ih=>
    obtain ⟨r,s⟩:=q
    simp [rationalSignCell,SAExpr.holds,ParameterRational.signExpr_exact,ih]

theorem rationalSignCell_size {n:ℕ}(F:List (ParameterRational n×ThomSign)):
    (rationalSignCell F).size=1+5*F.length:=by
  induction F with
  | nil=>rfl
  | cons q qs ih=>
    obtain ⟨r,s⟩:=q
    simp [rationalSignCell,SAExpr.size,ParameterRational.signExpr_size,ih];omega

theorem rationalSignCell_degree {n D:ℕ}(F:List (ParameterRational n×ThomSign))
    (hF:∀q∈F,q.1.num.totalDegree≤D∧q.1.den.totalDegree≤D):
    (rationalSignCell F).degree≤2*D:=by
  induction F with
  | nil=>simp [rationalSignCell,SAExpr.degree]
  | cons q qs ih=>
    obtain ⟨r,s⟩:=q
    simp only [rationalSignCell,SAExpr.degree,max_le_iff]
    exact ⟨ParameterRational.signExpr_degree r s (hF (r,s) (by simp)).1
      (hF (r,s) (by simp)).2,ih (fun q hq=>hF q (by simp [hq]))⟩

end
end R604
