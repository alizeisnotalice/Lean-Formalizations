module
public import R604.ActualExteriorPolynomialSigns

@[expose] public section
namespace R604
open Polynomial SignType Set
noncomputable section

def parameterInfinityExpr {n:ℕ}(negative:Bool):SAExpr (n+1)→SAExpr n
  | .truth=>.truth
  | .falsity=>.falsity
  | .eqZero p=>parameterPolynomialZeroExpr (splitLastPolynomial p)
  | .gtZero p=>rationalInfinitySignExpr (rationalizeParameterPolynomial (splitLastPolynomial p)) negative .positive
  | .neg a=>.neg (parameterInfinityExpr negative a)
  | .conj a b=>.conj (parameterInfinityExpr negative a) (parameterInfinityExpr negative b)
  | .disj a b=>.disj (parameterInfinityExpr negative a) (parameterInfinityExpr negative b)

theorem rationalInfinityValue_zero_iff (P:Polynomial ℝ)(negative:Bool):
    rationalInfinityValue P negative=0↔P=0:=by
  cases negative <;> simp [rationalInfinityValue]

theorem parameterInfinityExpr_exact {n:ℕ}(negative:Bool)(a:SAExpr (n+1))(y:Ambient n)(t:ℝ)
    (h:∀p∈a.atoms,
      sign ((parameterPolynomialSpecialize (splitLastPolynomial p) y).eval t)=
      sign (rationalInfinityValue (parameterPolynomialSpecialize (splitLastPolynomial p) y) negative)):
    (parameterInfinityExpr negative a).holds y↔a.holds (concatAmbient y (scalarPoint t)):=by
  induction a with
  | truth|falsity=>rfl
  | eqZero p=>
    change (parameterPolynomialZeroExpr (splitLastPolynomial p)).holds y↔
      saEval p (concatAmbient y (scalarPoint t))=0
    rw [parameterPolynomialZeroExpr_exact,←splitLastPolynomial_eval]
    have hs:=h p (Finset.mem_singleton_self _)
    have hz:(parameterPolynomialSpecialize (splitLastPolynomial p) y).eval t=0↔
        rationalInfinityValue (parameterPolynomialSpecialize (splitLastPolynomial p) y) negative=0:=by
      exact ⟨fun hz=>sign_eq_zero_iff.mp (hs.symm.trans (sign_eq_zero_iff.mpr hz)),
        fun hz=>sign_eq_zero_iff.mp (hs.trans (sign_eq_zero_iff.mpr hz))⟩
    exact ((hz.trans (rationalInfinityValue_zero_iff _ _))).symm
  | gtZero p=>
    change (rationalInfinitySignExpr _ negative .positive).holds y↔
      0<saEval p (concatAmbient y (scalarPoint t))
    rw [rationalInfinitySignExpr_exact,rationalizeParameterPolynomial_value,←splitLastPolynomial_eval]
    have hs:=h p (Finset.mem_singleton_self _)
    constructor
    · rintro ⟨_,_,hpos⟩
      exact sign_eq_one_iff.mp (hs.trans hpos)
    · intro hp
      have hsg:=sign_eq_one_iff.mpr hp
      rw [hs] at hsg
      refine ⟨rationalizeParameterPolynomial_valid _ _,?_,hsg⟩
      intro hn
      rw [hn] at hsg
      simp [rationalInfinityValue] at hsg
  | neg a ih=>
    exact not_congr (ih h)
  | conj a b ia ib|disj a b ia ib=>
    have ha:=ia (fun p hp=>h p (Finset.mem_union_left _ hp))
    have hb:=ib (fun p hp=>h p (Finset.mem_union_right _ hp))
    simp only [parameterInfinityExpr,SAExpr.holds,ha,hb]

theorem actual_parameterInfinityExpr_exterior {n:ℕ}(negative:Bool)(a:SAExpr (n+1))(y:Ambient n)
    (P:Polynomial ℝ)(hp:P≠0)(hCut:(trueFiberExpr a y).realCut⊆P.roots.toFinset):
    (parameterInfinityExpr negative a).holds y↔
      a.holds (concatAmbient y (scalarPoint (if negative then -(P.cauchyBound:ℝ) else (P.cauchyBound:ℝ)))):=by
  apply parameterInfinityExpr_exact
  intro p hpA
  exact actual_parameter_atom_exterior_sign a y P hp hCut p hpA negative

end
end R604
