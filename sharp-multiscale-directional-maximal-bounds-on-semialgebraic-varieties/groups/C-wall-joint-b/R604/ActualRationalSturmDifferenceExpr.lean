module
public import R604.ActualRationalInfinityPattern

@[expose] public section
namespace R604
open Polynomial Set SignType List
noncomputable section

def rationalSturmDifference (p q:Polynomial ℝ):ℤ:=
  sturmSignVariations p q (fun s=>sign ((-1)^s.natDegree*s.leadingCoeff)) -
  sturmSignVariations p q (sign ∘ leadingCoeff)

def rationalSturmDifferenceExpr {n:ℕ}(P Q:ParameterRationalPolynomial n)(k:ℤ):SAExpr n:=
  .conj (rationalPolynomialValidExpr P) (.conj (rationalPolynomialValidExpr Q)
    (SAExpr.orList ((rationalSturmBranches P Q Q.length).flatMap (fun b=>
      (rationalInfinityPatterns true b.2).flatMap (fun lo=>
        ((rationalInfinityPatterns false b.2).filter (fun hi=>
          (lo.2.signVariations:ℤ)-hi.2.signVariations=k)).map (fun hi=>
            .conj b.1 (.conj lo.1 hi.1)))))))

theorem rationalSturmDifference_map {n:ℕ}(b:SturmParameterBranch n)(x:Ambient n)
    (P Q:ParameterRationalPolynomial n)
    (he:rationalSturmBranchValue b x=sturmSeq (P.value x) (Q.value x)):
    rationalSturmDifference (P.value x) (Q.value x)=
      ((b.2.map (fun p=>sign (rationalInfinityValue (p.value x) true))).signVariations:ℤ)-
      (b.2.map (fun p=>sign (rationalInfinityValue (p.value x) false))).signVariations:=by
  unfold rationalSturmDifference Polynomial.sturmSignVariations
  rw [←he]
  simp [rationalSturmBranchValue,List.map_map,Function.comp_def,rationalInfinityValue]

/-- Exact genuine joint quantifier-free parameter description for
the signed Sturm-variation difference, on the valid input domain.
The branch tree is finite and sound; its polynomial-size compression
is deliberately not claimed here. -/
theorem rationalSturmDifferenceExpr_exact {n:ℕ}(P Q:ParameterRationalPolynomial n)(k:ℤ)
    (x:Ambient n):
    (rationalSturmDifferenceExpr P Q k).holds x↔
      P.valid x∧Q.valid x∧rationalSturmDifference (P.value x) (Q.value x)=k:=by
  simp only [rationalSturmDifferenceExpr,SAExpr.holds,rationalPolynomialValidExpr_exact,
    SAExpr.orList_exact,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hp,hq,a,⟨b,hb,lo,hlo,hi,⟨hhi,hk⟩,rfl⟩,ha⟩
    change b.1.holds x∧lo.1.holds x∧hi.1.holds x at ha
    have he:=(rationalSturmBranches_sound P Q _ x b hb ha.1).2
    have hL:=rationalInfinityPatterns_sound true b.2 x lo hlo ha.2.1
    have hH:=rationalInfinityPatterns_sound false b.2 x hi hhi ha.2.2
    exact ⟨hp,hq,by rw [rationalSturmDifference_map b x P Q he,←hL,←hH];exact hk⟩
  · rintro ⟨hp,hq,hk⟩
    obtain ⟨b,hb,hx,hvalid,hval⟩:=actual_parameter_sturm_finite_guard_cover P Q x hp hq
    have hP:∀r∈b.2,r.valid x∧r.value x≠0:=by
      intro r hr
      refine ⟨hvalid r hr,?_⟩
      apply Polynomial.ne_zero_of_mem_sturmSeq
      rw [←hval]
      exact List.mem_map_of_mem hr
    obtain ⟨lo,hlo,hL,hLv⟩:=rationalInfinityPatterns_complete true b.2 x hP
    obtain ⟨hi,hhi,hH,hHv⟩:=rationalInfinityPatterns_complete false b.2 x hP
    have h:=rationalSturmDifference_map b x P Q hval
    rw [hk,←hLv,←hHv] at h
    exact ⟨hp,hq,_,⟨b,hb,lo,hlo,hi,⟨hhi,h.symm⟩,rfl⟩,⟨hx,hL,hH⟩⟩

end
end R604
