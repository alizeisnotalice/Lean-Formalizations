module
public import R604.ActualRationalSturmCoverage

@[expose] public section
namespace R604
open Polynomial SignType Set
noncomputable section

def SAExpr.orList {n:ℕ}(F:List (SAExpr n)):SAExpr n:=
  match F with | []=>.falsity | a::as=>.disj a (SAExpr.orList as)

theorem SAExpr.orList_exact {n:ℕ}(F:List (SAExpr n))(x:Ambient n):
    (SAExpr.orList F).holds x↔∃a∈F,a.holds x:=by
  induction F with
  | nil=>simp [SAExpr.orList,SAExpr.holds]
  | cons a as ih=>simp [SAExpr.orList,SAExpr.holds,ih]

def rationalInfinityCoefficient {n:ℕ}(P:ParameterRationalPolynomial n)(negative:Bool)(m:ℕ):ParameterRational n:=
  (ParameterRational.ofPolynomial (MvPolynomial.C (if negative then (-1:ℝ)^m else 1))).mul
    (rationalPolynomialCoeff P m)

def rationalInfinityValue (p:Polynomial ℝ)(negative:Bool):ℝ:=
  (if negative then (-1:ℝ)^p.natDegree else 1)*p.leadingCoeff

theorem rationalInfinityCoefficient_correct {n:ℕ}(P:ParameterRationalPolynomial n)(negative:Bool)(m:ℕ)
    (x:Ambient n)(hv:P.valid x)(hd:(P.value x).degree=m):
    (rationalInfinityCoefficient P negative m).valid x∧
      (rationalInfinityCoefficient P negative m).value x=rationalInfinityValue (P.value x) negative:=by
  have hn:P.value x≠0:=by intro h;rw [h,Polynomial.degree_zero] at hd;simp at hd
  have hm:(P.value x).natDegree=m:=by
    exact_mod_cast (Polynomial.degree_eq_natDegree hn).symm.trans hd
  refine ⟨ParameterRational.mul_valid _ _ _ (ParameterRational.ofPolynomial_valid _ _)
      (rationalPolynomialCoeff_valid P m x hv),?_⟩
  simp [rationalInfinityCoefficient,ParameterRational.mul_value,ParameterRational.ofPolynomial_value,
    saEval,rationalPolynomialCoeff_value,rationalInfinityValue,←hm]

def rationalInfinitySignExpr {n:ℕ}(P:ParameterRationalPolynomial n)(negative:Bool)(s:ThomSign):SAExpr n:=
  SAExpr.orList ((List.range P.length).map (fun m=>
    .conj (rationalPolynomialDegreeExpr P m) ((rationalInfinityCoefficient P negative m).signExpr s)))

theorem rationalInfinitySignExpr_exact {n:ℕ}(P:ParameterRationalPolynomial n)(negative:Bool)(s:ThomSign)
    (x:Ambient n):
    (rationalInfinitySignExpr P negative s).holds x↔
      P.valid x∧P.value x≠0∧sign (rationalInfinityValue (P.value x) negative)=thomSignValue s:=by
  simp only [rationalInfinitySignExpr,SAExpr.orList_exact,List.mem_map]
  constructor
  · rintro ⟨a,⟨m,hm,rfl⟩,ha⟩
    change (rationalPolynomialDegreeExpr P m).holds x∧
      ((rationalInfinityCoefficient P negative m).signExpr s).holds x at ha
    obtain ⟨hv,hd⟩:=(rationalPolynomialDegreeExpr_exact P m x).mp ha.1
    have hn:P.value x≠0:=by intro h;rw [h,Polynomial.degree_zero] at hd;simp at hd
    have hi:=rationalInfinityCoefficient_correct P negative m x hv hd
    have hs:=(ParameterRational.signExpr_exact _ s x).mp ha.2
    exact ⟨hv,hn,by simpa [hi.2] using hs.2⟩
  · rintro ⟨hv,hn,hs⟩
    let m:=(P.value x).natDegree
    have hd:(P.value x).degree=m:=Polynomial.degree_eq_natDegree hn
    have hm:m<P.length:=by
      have h:=rationalPolynomial_degree_lt_length P x
      rw [hd] at h
      exact_mod_cast h
    have hi:=rationalInfinityCoefficient_correct P negative m x hv hd
    refine ⟨_,⟨m,List.mem_range.mpr hm,rfl⟩,?_⟩
    exact ⟨(rationalPolynomialDegreeExpr_exact P m x).mpr ⟨hv,hd⟩,
      (ParameterRational.signExpr_exact _ s x).mpr ⟨hi.1,by simpa [hi.2] using hs⟩⟩

end
end R604
