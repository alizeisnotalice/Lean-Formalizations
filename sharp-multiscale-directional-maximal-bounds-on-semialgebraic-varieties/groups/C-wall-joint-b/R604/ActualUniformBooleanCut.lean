module
public import R604.ActualComplexRealPartCut

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadUniformBooleanCut {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):Finset ℝ:=
  a.atoms.biUnion (fun p=>cadComplexRealPartCut p y)

theorem cadUniformBooleanCut_card {n D:ℕ}(a:SAExpr (n+1))(hS:a.size≤D)(hD:a.degree≤D)(y:Ambient n):
    (cadUniformBooleanCut a y).card≤D^2:=by
  unfold cadUniformBooleanCut
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum fun p hp=>cadComplexRealPartCut_card p ((a.atoms_degree p hp).trans hD) y).trans
  rw [Finset.sum_const,nsmul_eq_mul,pow_two]
  exact Nat.mul_le_mul_right _ (a.atoms_card.trans hS)

def cadUniformBooleanCutFormula {n D:ℕ}(a:SAExpr (n+1))(hD:a.degree≤D):SAExpr (n+1):=
  SAExpr.orList (a.atoms.attach.toList.map (fun p=>cadComplexRealPartFormula p.val ((a.atoms_degree _ p.property).trans hD)))

theorem cadUniformBooleanCutFormula_exact {n D:ℕ}(a:SAExpr (n+1))(hD:a.degree≤D)(y:Ambient n)(t:ℝ):
    (cadUniformBooleanCutFormula a hD).holds (concatAmbient y (scalarPoint t))↔t∈cadUniformBooleanCut a y:=by
  unfold cadUniformBooleanCutFormula cadUniformBooleanCut
  simp only [SAExpr.orList_exact,List.mem_map,Finset.mem_toList,Finset.mem_attach,true_and,exists_exists_and_eq_and]
  constructor
  · rintro ⟨b,⟨p,rfl⟩,hb⟩
    exact Finset.mem_biUnion.mpr ⟨p.val,p.property,(cadComplexRealPartFormula_exact _ _ _ _).mp hb⟩
  · intro h
    obtain ⟨p,hp,ht⟩:=Finset.mem_biUnion.mp h
    refine ⟨_,⟨⟨p,hp⟩,rfl⟩,(cadComplexRealPartFormula_exact _ _ _ _).mpr ht⟩

def cadUniformBooleanCutBudget (n D:ℕ):ℕ:=1+D*(cadQEBudget (n+1) (2*(D+1)+6)+1)+cadQEBudget (n+1) (2*(D+1)+6)

theorem cadUniformBooleanCutFormula_bound {n D:ℕ}(a:SAExpr (n+1))(hS:a.size≤D)(hD:a.degree≤D):
    (cadUniformBooleanCutFormula a hD).size≤cadUniformBooleanCutBudget n D∧
      (cadUniformBooleanCutFormula a hD).degree≤cadUniformBooleanCutBudget n D:=by
  unfold cadUniformBooleanCutFormula
  let B:=cadQEBudget (n+1) (2*(D+1)+6)
  have H:=SAExpr.orList_bound (a.atoms.attach.toList.map (fun p=>cadComplexRealPartFormula p.val ((a.atoms_degree _ p.property).trans hD))) (S:=B) (D:=B) (by
    intro b hb
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hb
    exact cadComplexRealPartFormula_bound _ _)
  have hCount:(a.atoms.attach.toList.map (fun p=>cadComplexRealPartFormula p.val ((a.atoms_degree _ p.property).trans hD))).length≤D:=by
    simp only [List.length_map,Finset.length_toList,Finset.card_attach]
    exact a.atoms_card.trans hS
  refine ⟨H.1.trans ?_,H.2.trans ?_⟩
  · unfold cadUniformBooleanCutBudget
    change _≤1+D*(B+1)+B
    have HH:=Nat.mul_le_mul_right (B+1) hCount
    omega
  · unfold cadUniformBooleanCutBudget
    change B≤1+D*(B+1)+B
    omega

theorem cadComplexRealPartCut_of_real_root {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(y:Ambient n)(t:ℝ)
    (h:t∈(parameterPolynomialSpecialize (splitLastPolynomial p) y).roots.toFinset):
    t∈cadComplexRealPartCut p y:=by
  let q:=parameterPolynomialSpecialize (splitLastPolynomial p) y
  have hq:q≠0:=by intro H;simpa [q,H] using h
  have hf:Function.Injective Complex.ofRealHom:=Complex.ofReal_injective
  have hqc:q.map Complex.ofRealHom≠0:=fun H=>hq ((Polynomial.map_eq_zero_iff hf).mp H)
  have ht:q.eval t=0:=(Polynomial.mem_roots hq).mp (Multiset.mem_toFinset.mp h)
  refine Finset.mem_image.mpr ⟨(t:ℂ),Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqc).mpr ?_),Complex.ofReal_re t⟩
  change (q.map Complex.ofRealHom).eval (Complex.ofRealHom t)=0
  rw [Polynomial.eval_map_apply Complex.ofRealHom,ht,map_zero]

theorem cadUniformBooleanCut_real_subset {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    (trueFiberExpr a y).realCut⊆cadUniformBooleanCut a y:=by
  intro t ht
  have ht0:(mvToUnivariate (trueFiberExpr a y).cutPolynomial).eval t=0:=
    (Polynomial.mem_roots (mvToUnivariate_ne_zero (trueFiberExpr a y).cutPolynomial_ne_zero)).mp (Multiset.mem_toFinset.mp ht)
  rw [mvToUnivariate_eval] at ht0
  unfold SAExpr.cutPolynomial saEval at ht0
  rw [map_prod] at ht0
  obtain ⟨r,hr,hrz⟩:=Finset.prod_eq_zero_iff.mp ht0
  obtain ⟨hrA,hrNZ⟩:=Finset.mem_filter.mp hr
  change r∈(a.subst (scalarFiberPolynomials (m:=1) y)).atoms at hrA
  rw [SAExpr.atoms_subst_actual] at hrA
  obtain ⟨p,hpa,rfl⟩:=Finset.mem_image.mp hrA
  have hP:=splitLastPolynomial_specialization p y
  have hpNZ:parameterPolynomialSpecialize (splitLastPolynomial p) y≠0:=by
    rw [hP];exact mvToUnivariate_ne_zero hrNZ
  have hpr:t∈(parameterPolynomialSpecialize (splitLastPolynomial p) y).roots.toFinset:=by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hpNZ).mpr
    rw [Polynomial.IsRoot,hP,mvToUnivariate_eval]
    exact hrz
  exact Finset.mem_biUnion.mpr ⟨p,hpa,cadComplexRealPartCut_of_real_root p y t hpr⟩

theorem cadUniformBooleanCut_constancy {n:ℕ}(a:SAExpr (n+1))(y:Ambient n){S:Set ℝ}(hS:OrdConnected S)
    (hNo:∀t∈S,t∉cadUniformBooleanCut a y){u v:ℝ}(hu:u∈S)(hv:v∈S):
    a.holds (concatAmbient y (scalarPoint u))↔a.holds (concatAmbient y (scalarPoint v)):=by
  rw [←trueFiberExpr_evaluation,←trueFiberExpr_evaluation]
  rcases le_total u v with h|h
  · exact (trueFiberExpr a y).same_on_cut_free h (fun t ht hroot=>hNo t (hS.out hu hv ht) (cadUniformBooleanCut_real_subset a y hroot))
  · exact ((trueFiberExpr a y).same_on_cut_free h (fun t ht hroot=>hNo t (hS.out hv hu ht) (cadUniformBooleanCut_real_subset a y hroot))).symm

end
end R604
