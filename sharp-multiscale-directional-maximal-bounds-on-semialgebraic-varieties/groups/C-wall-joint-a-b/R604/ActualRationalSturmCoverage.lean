module
public import R604.ActualRationalSturmBranches

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

theorem rationalSturmBase_covers_zero_left {n:ℕ}(P Q:ParameterRationalPolynomial n)(x:Ambient n)
    (hp:P.valid x)(hz:P.value x=0):
    ∃ b∈rationalSturmBase P Q,b.1.holds x:=by
  exact ⟨(rationalPolynomialZeroExpr P,[]),by simp [rationalSturmBase],
    (rationalPolynomialZeroExpr_exact P x).mpr ⟨hp,hz⟩⟩

theorem rationalSturmBase_covers_zero_right {n:ℕ}(P Q:ParameterRationalPolynomial n)(x:Ambient n)
    (hp:P.valid x)(hq:Q.valid x)(hn:P.value x≠0)(hz:Q.value x=0):
    ∃ b∈rationalSturmBase P Q,b.1.holds x:=by
  refine ⟨(.conj (rationalPolynomialNonzeroExpr P) (rationalPolynomialZeroExpr Q),[P]),
    by simp [rationalSturmBase],?_⟩
  exact ⟨(rationalPolynomialNonzeroExpr_exact P x).mpr ⟨hp,hn⟩,
    (rationalPolynomialZeroExpr_exact Q x).mpr ⟨hq,hz⟩⟩

/-- The exact polynomial guard collection covers every valid
parameter, including every possible degree drop and all zero cases.
Its cardinality is finite, but this direct exhaustive tree is not
claimed to have the polynomial complexity needed in the paper. -/
theorem rationalSturmBranches_complete {n:ℕ}(P Q:ParameterRationalPolynomial n)(d:ℕ)(x:Ambient n)
    (hp:P.valid x)(hq:Q.valid x)(hdeg:(Q.value x).degree<d):
    ∃ b∈rationalSturmBranches P Q d,b.1.holds x:=by
  induction d generalizing P Q with
  | zero=>
    have hz:Q.value x=0:=by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hdeg
      ext i; exact hdeg i (Nat.zero_le _)
    by_cases hzp:P.value x=0
    · exact rationalSturmBase_covers_zero_left P Q x hp hzp
    · exact rationalSturmBase_covers_zero_right P Q x hp hq hzp hz
  | succ d ih=>
    by_cases hP:P.value x=0
    · obtain ⟨b,hb,h⟩:=rationalSturmBase_covers_zero_left P Q x hp hP
      exact ⟨b,List.mem_append_left _ hb,h⟩
    · by_cases hQ:Q.value x=0
      · obtain ⟨b,hb,h⟩:=rationalSturmBase_covers_zero_right P Q x hp hq hP hQ
        exact ⟨b,List.mem_append_left _ hb,h⟩
      · let m:=(Q.value x).natDegree
        have hM:(Q.value x).degree=m:=Polynomial.degree_eq_natDegree hQ
        have hmd:m<d+1:=by rw [hM] at hdeg;exact_mod_cast hdeg
        obtain ⟨hR,hRv⟩:=rationalSturmNext_exact P Q m x hp hq hM
        have hd : ((rationalSturmNext P Q m).value x).degree < d := by
          rw [hRv]
          apply (Polynomial.degree_mod_lt _ hQ).trans_le
          rw [hM]
          exact_mod_cast (Nat.lt_succ_iff.mp hmd)
        obtain ⟨b,hb,hbx⟩:=ih Q (rationalSturmNext P Q m) hq hR hd
        let B:SturmParameterBranch n:=
          (.conj (rationalPolynomialNonzeroExpr P) (.conj (rationalPolynomialDegreeExpr Q m) b.1),P::b.2)
        refine ⟨B,?_,?_⟩
        · apply List.mem_append_right
          apply List.mem_flatMap.mpr
          exact ⟨m,List.mem_range.mpr hmd,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
        · exact ⟨(rationalPolynomialNonzeroExpr_exact P x).mpr ⟨hp,hP⟩,
            (rationalPolynomialDegreeExpr_exact Q m x).mpr ⟨hq,hM⟩,hbx⟩

theorem actual_parameter_sturm_finite_guard_cover {n:ℕ}(P Q:ParameterRationalPolynomial n)(x:Ambient n)
    (hp:P.valid x)(hq:Q.valid x):
    ∃b∈rationalSturmBranches P Q Q.length,b.1.holds x∧
      (∀r∈b.2,r.valid x)∧rationalSturmBranchValue b x=sturmSeq (P.value x) (Q.value x):=by
  obtain ⟨b,hb,hx⟩:=rationalSturmBranches_complete P Q Q.length x hp hq
    (rationalPolynomial_degree_lt_length Q x)
  exact ⟨b,hb,hx,rationalSturmBranches_sound P Q Q.length x b hb hx⟩

end
end R604
