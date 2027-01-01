module
public import R604.ActualQuantitativeFiniteFiberGraphs

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadTranslationChoiceGraphBudgetPoly (n:ℕ):ℕ[X]:=
  (cadFiniteFiberGraphBudgetPoly (n+4)).comp (cadTranslationWitnessBudgetPoly n)

/-- The original finite candidate constants can in addition be organized
as polynomially many actual single-valued semialgebraic graphs over the
joint parameter and endpoint coordinates. -/
theorem actual_lemma_5_2_single_valued_choices {n D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}
    (hS:SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)):
    ∃L:Finset (SAExpr (n+5)),L.card≤(cadTranslationChoiceGraphBudgetPoly n).eval D∧
      (∀B∈L,lastCoordinateGraph B.denotation∧B.size≤(cadTranslationChoiceGraphBudgetPoly n).eval D∧B.degree≤(cadTranslationChoiceGraphBudgetPoly n).eval D)∧
      ∀y∈V,∀a c l r,a<c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→(∀t∈Ioo a c,DifferentiableAt ℝ (g y) t)→
        ∀t∈Ioo a c,∃B∈L,∃q:ℝ,B.holds (cadTuplePoint y ![a,c,l,r,q])∧
          |g y t-q| ≤ (((cadTranslationConstantPoly n).eval D:ℕ):ℝ)*markerDistance l r t * |deriv (g y) t|:=by
  obtain ⟨B,hBS,hBD,C,hC,hNum⟩:=actual_lemma_5_2_uniform_full hS
  obtain ⟨L,hL,hProp,hCover⟩:=actual_quantitative_finite_fiber_root_graphs B hBS hBD
  unfold cadTranslationChoiceGraphBudgetPoly
  rw [Polynomial.eval_comp]
  refine ⟨L,hL,fun A hA=>⟨(hProp A hA).1,(hProp A hA).2.2.1,(hProp A hA).2.2.2⟩,?_⟩
  intro y hy a c l r hac hDom hSub hg t ht
  obtain ⟨q,hq,hQ⟩:=hNum y hy a c l r hac hDom hSub hg t ht
  let y':Ambient (n+4):=cadTuplePoint y ![a,c,l,r]
  have he:∀q:ℝ,concatAmbient y' (scalarPoint q)=cadTuplePoint y ![a,c,l,r,q]:=by
    intro q
    unfold y'
    rw [cadTuplePoint_append]
    congr 1;funext i;fin_cases i <;> rfl
  have hEq:{q:ℝ|B.holds (concatAmbient y' (scalarPoint q))}=(C y a c l r:Set ℝ):=by
    ext q
    change B.holds (concatAmbient y' (scalarPoint q))↔q∈C y a c l r
    rw [he]
    exact (hC y hy a c l r).2 q
  have hFin:Set.Finite {q:ℝ|B.holds (concatAmbient y' (scalarPoint q))}:=hEq.symm ▸ (C y a c l r).finite_toSet
  have hBQ:B.holds (concatAmbient y' (scalarPoint q)):=by rw [he];exact ((hC y hy a c l r).2 q).mpr hq
  obtain ⟨A,hAL,hAq⟩:=hCover y' hFin q hBQ
  rw [he] at hAq
  exact ⟨A,hAL,q,hAq,hQ⟩

end
end R604
