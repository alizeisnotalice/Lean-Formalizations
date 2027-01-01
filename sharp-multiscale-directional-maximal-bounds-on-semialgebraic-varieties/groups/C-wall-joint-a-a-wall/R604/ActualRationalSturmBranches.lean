module
public import R604.ActualRationalPolynomialDegreeBranches

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

abbrev SturmParameterBranch (n:ℕ):=SAExpr n×List (ParameterRationalPolynomial n)

def rationalPolynomialNonzeroExpr {n:ℕ}(P:ParameterRationalPolynomial n):SAExpr n:=
  .conj (rationalPolynomialValidExpr P) (.neg (rationalPolynomialZeroExpr P))

theorem rationalPolynomialNonzeroExpr_exact {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n):
    (rationalPolynomialNonzeroExpr P).holds x↔P.valid x∧P.value x≠0:=by
  simp only [rationalPolynomialNonzeroExpr,SAExpr.holds,rationalPolynomialValidExpr_exact,
    rationalPolynomialZeroExpr_exact]
  tauto

def rationalSturmBase {n:ℕ}(P Q:ParameterRationalPolynomial n):List (SturmParameterBranch n):=
  [(rationalPolynomialZeroExpr P,[]),
    (.conj (rationalPolynomialNonzeroExpr P) (rationalPolynomialZeroExpr Q),[P])]

def rationalSturmNext {n:ℕ}(P Q:ParameterRationalPolynomial n)(m:ℕ):ParameterRationalPolynomial n:=
  let NP:=rationalPolynomialScale (ParameterRational.ofPolynomial (-1)) P
  rationalPolynomialRemainder NP Q m NP.length

theorem rationalSturmNext_exact {n:ℕ}(P Q:ParameterRationalPolynomial n)(m:ℕ)(x:Ambient n)
    (hp:P.valid x)(hq:Q.valid x)(hdeg:(Q.value x).degree=m):
    (rationalSturmNext P Q m).valid x∧(rationalSturmNext P Q m).value x= -(P.value x) % Q.value x:=by
  let NP:=rationalPolynomialScale (ParameterRational.ofPolynomial (-1)) P
  have hn:NP.valid x:=rationalPolynomialScale_valid _ P x (ParameterRational.ofPolynomial_valid _ _) hp
  have hv:NP.value x= -(P.value x):=by
    simp [NP,rationalPolynomialScale_value,ParameterRational.ofPolynomial_value,saEval]
  have hq0:Q.value x≠0:=by intro h;rw [h,Polynomial.degree_zero] at hdeg; simp at hdeg
  have hm:(Q.value x).natDegree=m:=by
    exact_mod_cast (Polynomial.degree_eq_natDegree hq0).symm.trans hdeg
  have hcoeff:(Q.value x).coeff m≠0:=by
    rw [←hm,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  obtain ⟨hvalid,hval⟩:=rationalPolynomialRemainder_correct NP Q m NP.length x hn hq
    (rationalPolynomial_degree_lt_length NP x) hdeg.le hcoeff
  exact ⟨hvalid,hval.trans (by rw [hv])⟩

def rationalSturmBranches {n:ℕ}(P Q:ParameterRationalPolynomial n):ℕ→List (SturmParameterBranch n)
  | 0=>rationalSturmBase P Q
  | d+1=>rationalSturmBase P Q ++
    (List.range (d+1)).flatMap (fun m=>
      (rationalSturmBranches Q (rationalSturmNext P Q m) d).map
        (fun b=>(.conj (rationalPolynomialNonzeroExpr P)
          (.conj (rationalPolynomialDegreeExpr Q m) b.1),P::b.2)))

def rationalSturmBranchValue {n:ℕ}(b:SturmParameterBranch n)(x:Ambient n):List (Polynomial ℝ):=
  b.2.map (fun r=>r.value x)

theorem rationalSturmBase_sound {n:ℕ}(P Q:ParameterRationalPolynomial n)(x:Ambient n)
    (b:SturmParameterBranch n)(hb:b∈rationalSturmBase P Q)(hx:b.1.holds x):
    (∀r∈b.2,r.valid x)∧rationalSturmBranchValue b x=sturmSeq (P.value x) (Q.value x):=by
  simp only [rationalSturmBase,List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with rfl|rfl
  · change (rationalPolynomialZeroExpr P).holds x at hx
    simp [rationalSturmBranchValue,(rationalPolynomialZeroExpr_exact P x).mp hx |>.2]
  · change (rationalPolynomialNonzeroExpr P).holds x∧(rationalPolynomialZeroExpr Q).holds x at hx
    obtain ⟨hp,hn⟩:=(rationalPolynomialNonzeroExpr_exact P x).mp hx.1
    have hq:=(rationalPolynomialZeroExpr_exact Q x).mp hx.2
    simp [rationalSturmBranchValue,hp,hn,hq.2]

/-- Every enumerated finite branch on which its actual polynomial
sign tests hold returns exactly the kernel's Sturm sequence, with
all intermediate denominator domains valid. -/
theorem rationalSturmBranches_sound {n:ℕ}(P Q:ParameterRationalPolynomial n)(d:ℕ)(x:Ambient n)
    (b:SturmParameterBranch n)(hb:b∈rationalSturmBranches P Q d)(hx:b.1.holds x):
    (∀r∈b.2,r.valid x)∧rationalSturmBranchValue b x=sturmSeq (P.value x) (Q.value x):=by
  induction d generalizing P Q b with
  | zero=>exact rationalSturmBase_sound P Q x b hb hx
  | succ d ih=>
    simp only [rationalSturmBranches,List.mem_append,List.mem_flatMap] at hb
    rcases hb with hb|⟨m,hm,hb⟩
    · exact rationalSturmBase_sound P Q x b hb hx
    · obtain ⟨b',hb',rfl⟩:=List.mem_map.mp hb
      change (rationalPolynomialNonzeroExpr P).holds x∧
        (rationalPolynomialDegreeExpr Q m).holds x∧b'.1.holds x at hx
      obtain ⟨hp,hpnz⟩:=(rationalPolynomialNonzeroExpr_exact P x).mp hx.1
      obtain ⟨hq,hd⟩:=(rationalPolynomialDegreeExpr_exact Q m x).mp hx.2.1
      have H:=rationalSturmNext_exact P Q m x hp hq hd
      obtain ⟨hv,he⟩:=ih Q _ b' hb' hx.2.2
      refine ⟨?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact hp
        · exact hv r hr
      · change P.value x::rationalSturmBranchValue b' x=_
        rw [he,H.2,Polynomial.sturmSeq_cons hpnz]

end
end R604
