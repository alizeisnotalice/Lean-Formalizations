module
public import R604.ActualTarskiBooleanCounting

@[expose] public section
namespace R604
open Set Polynomial SignType
noncomputable section

/-- Elimination of a single real variable from an actual Boolean
polynomial formula by Sturm sign variation and evaluation at the
explicit exterior representatives. The general coefficient-parameter
complexity estimate is not a consequence of this finite formula alone. -/
theorem actual_sturm_boolean_existence (a:SAExpr 1):
    (∃t:ℝ,a.holds (scalarPoint t))↔
    let p:=mvToUnivariate a.cutPolynomial
    a.holds (scalarPoint (p.cauchyBound:ℝ)) ∨
    a.holds (scalarPoint (-(p.cauchyBound:ℝ))) ∨
    0<sturmBooleanCount p a.finiteSignQueries ∨
    0<sturmBooleanCount p.derivative a.finiteSignQueries:=by
  classical
  rw [actual_univariate_exists_iff_sample]
  simp only
  rw [←actual_sturm_boolean_root_existence,←actual_sturm_boolean_root_existence]
  simp only [SAExpr.realSample,SAExpr.realCut,Finset.mem_insert,Finset.mem_union]
  constructor
  · rintro ⟨t,h,hA⟩
    rcases h with rfl|rfl|h|h
    · exact Or.inl hA
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr (Or.inl ⟨t,h,hA⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t,h,hA⟩))
  · rintro (h|h|⟨t,h,hA⟩|⟨t,h,hA⟩)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr (Or.inl rfl),h⟩
    · exact ⟨t,Or.inr (Or.inr (Or.inl h)),hA⟩
    · exact ⟨t,Or.inr (Or.inr (Or.inr h)),hA⟩

end
end R604
