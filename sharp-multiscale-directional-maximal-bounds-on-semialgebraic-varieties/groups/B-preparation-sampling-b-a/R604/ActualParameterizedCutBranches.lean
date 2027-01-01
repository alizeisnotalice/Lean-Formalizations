module
public import R604.PublicPaperVocabulary
public import R604.ActualExternalSample

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: SAExpr.andList

theorem SAExpr.andList_exact {n:ℕ}(F:List (SAExpr n))(x:Ambient n):
    (SAExpr.andList F).holds x↔∀a∈F,a.holds x:=by
  induction F with
  | nil=>simp [SAExpr.andList,SAExpr.holds]
  | cons a as ih=>simp [SAExpr.andList,SAExpr.holds,ih]

def parameterPolynomialZeroExpr {n:ℕ}(p:ParameterPolynomial n):SAExpr n:=
  rationalPolynomialZeroExpr (rationalizeParameterPolynomial p)

theorem parameterPolynomialZeroExpr_exact {n:ℕ}(p:ParameterPolynomial n)(y:Ambient n):
    (parameterPolynomialZeroExpr p).holds y↔parameterPolynomialSpecialize p y=0:=by
  rw [parameterPolynomialZeroExpr,rationalPolynomialZeroExpr_exact,rationalizeParameterPolynomial_value]
  exact ⟨And.right,fun h=>⟨rationalizeParameterPolynomial_valid _ _,h⟩⟩

def parameterCutPolynomial {n:ℕ}(E:Finset (MvPolynomial (Fin (n+1)) ℝ)):ParameterPolynomial n:=
  ∏p∈E,splitLastPolynomial p

def parameterCutGuard {n:ℕ}(a:SAExpr (n+1))(E:Finset (MvPolynomial (Fin (n+1)) ℝ)):SAExpr n:=by
  classical
  exact SAExpr.andList (a.atoms.toList.map (fun p=>
    if p∈E then .neg (parameterPolynomialZeroExpr (splitLastPolynomial p))
    else parameterPolynomialZeroExpr (splitLastPolynomial p)))

theorem parameterCutGuard_exact {n:ℕ}(a:SAExpr (n+1))(E:Finset (MvPolynomial (Fin (n+1)) ℝ))
    (y:Ambient n):
    (parameterCutGuard a E).holds y↔∀p∈a.atoms,p∈E↔parameterPolynomialSpecialize (splitLastPolynomial p) y≠0:=by
  classical
  simp only [parameterCutGuard,SAExpr.andList_exact,List.mem_map]
  constructor
  · intro h p hp
    have H:=h _ ⟨p,Finset.mem_toList.mpr hp,rfl⟩
    by_cases he:p∈E
    · simp [he,SAExpr.holds,parameterPolynomialZeroExpr_exact] at H
      simp [he,H]
    · simp [he,parameterPolynomialZeroExpr_exact] at H
      simp [he,H]
  · intro h b hb
    obtain ⟨p,hp,rfl⟩:=hb
    have H:=h p (Finset.mem_toList.mp hp)
    by_cases he:p∈E
    · simpa [he,SAExpr.holds,parameterPolynomialZeroExpr_exact] using H.mp he
    · have hz:parameterPolynomialSpecialize (splitLastPolynomial p) y=0:=by
        by_contra! hn
        exact he (H.mpr hn)
      simpa [he,parameterPolynomialZeroExpr_exact] using hz

theorem parameterCutGuard_coverage {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    ∃E⊆a.atoms,(parameterCutGuard a E).holds y:=by
  classical
  let E:=a.atoms.filter (fun p=>parameterPolynomialSpecialize (splitLastPolynomial p) y≠0)
  exact ⟨E,Finset.filter_subset _ _,(parameterCutGuard_exact a E y).mpr
    (by intro p hp;simp [E,hp])⟩

theorem SAExpr.atoms_subst_actual {n m:ℕ}(a:SAExpr n)(F:Fin n→MvPolynomial (Fin m) ℝ):
    (a.subst F).atoms=a.atoms.image (saPolynomialSubst F):=by
  classical
  induction a <;> simp_all [SAExpr.subst,SAExpr.atoms,Finset.image_union]

theorem parameterCutPolynomial_specialize {n:ℕ}(E:Finset (MvPolynomial (Fin (n+1)) ℝ))(y:Ambient n):
    parameterPolynomialSpecialize (parameterCutPolynomial E) y=
      ∏p∈E,parameterPolynomialSpecialize (splitLastPolynomial p) y:=by
  simp [parameterPolynomialSpecialize,parameterCutPolynomial,Polynomial.map_prod]

theorem actual_parameter_cut_branch {n:ℕ}(a:SAExpr (n+1))(E:Finset (MvPolynomial (Fin (n+1)) ℝ))
    (y:Ambient n)(hE:E⊆a.atoms)(hg:(parameterCutGuard a E).holds y):
    let P:=parameterPolynomialSpecialize (parameterCutPolynomial E) y
    P≠0∧(trueFiberExpr a y).realCut⊆P.roots.toFinset:=by
  classical
  let P:=parameterPolynomialSpecialize (parameterCutPolynomial E) y
  have hG:=(parameterCutGuard_exact a E y).mp hg
  have hNZ:P≠0:=by
    unfold P
    rw [parameterCutPolynomial_specialize]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp=>(hG p (hE hp)).mp hp)
  refine ⟨hNZ,?_⟩
  intro t ht
  let A:=trueFiberExpr a y
  have ht0:(mvToUnivariate A.cutPolynomial).eval t=0:=
    (Polynomial.mem_roots (mvToUnivariate_ne_zero A.cutPolynomial_ne_zero)).mp (Multiset.mem_toFinset.mp ht)
  rw [mvToUnivariate_eval] at ht0
  unfold SAExpr.cutPolynomial saEval at ht0
  rw [map_prod] at ht0
  obtain ⟨r,hr,hrz⟩:=Finset.prod_eq_zero_iff.mp ht0
  obtain ⟨hrA,hrNZ⟩:=Finset.mem_filter.mp hr
  change r∈(a.subst (scalarFiberPolynomials (m:=1) y)).atoms at hrA
  rw [SAExpr.atoms_subst_actual] at hrA
  obtain ⟨p,hpa,rfl⟩:=Finset.mem_image.mp hrA
  have hS:=splitLastPolynomial_specialization p y
  have hpNZ:parameterPolynomialSpecialize (splitLastPolynomial p) y≠0:=by
    rw [hS];exact mvToUnivariate_ne_zero hrNZ
  have hpe: p∈E:=(hG p hpa).mpr hpNZ
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hNZ).mpr
  change P.eval t=0
  unfold P
  rw [parameterCutPolynomial_specialize,Polynomial.eval_prod]
  apply Finset.prod_eq_zero hpe
  rw [hS,mvToUnivariate_eval]
  exact hrz

end
end R604
