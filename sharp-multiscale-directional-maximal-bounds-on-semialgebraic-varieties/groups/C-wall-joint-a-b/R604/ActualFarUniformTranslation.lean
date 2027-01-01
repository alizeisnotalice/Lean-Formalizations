module
public import R604.ActualUniversalAffineQE
public import R604.ActualFarCanonicalStep

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000

def cadFarUniformWitnessPoly (m n:ℕ):ℕ[X]:=
  (cadTranslationWitnessBudgetPoly (AffineColumnParameters m n)).comp (cadUniversalAffineBudgetPoly m n)

def cadFarUniformCardPoly (m n:ℕ):ℕ[X]:=
  (cadTranslationAllCandidatesCardPoly (AffineColumnParameters m n)).comp (cadUniversalAffineBudgetPoly m n)

def cadFarUniformConstantPoly (m n:ℕ):ℕ[X]:=
  (cadTranslationConstantPoly (AffineColumnParameters m n)).comp (cadUniversalAffineBudgetPoly m n)

/-- One joint finite candidate relation in the original y, the literal
dual vector, the constant affine shift, and all interval endpoints.
In particular its defining polynomial complexity is independent
of the chosen far basis, the frequency and the point t. -/
theorem actual_far_uniform_translation_candidates {m n E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:Ambient m→ℝ→Ambient n)
    (A:SAExpr ((m+1)+n))(hAS:A.size≤E)(hAD:A.degree≤E)
    (hA:∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      A.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X y t):
    ∃B:SAExpr (AffineColumnParameters m n+5),
      B.size≤(cadFarUniformWitnessPoly m n).eval E∧B.degree≤(cadFarUniformWitnessPoly m n).eval E∧
      ∃C:Ambient m→Ambient n→ℝ→ℝ→ℝ→ℝ→ℝ→Finset ℝ,
        (∀y∈V,∀v q a c l r,(C y v q a c l r).card≤(cadFarUniformCardPoly m n).eval E∧
          ∀z:ℝ,B.holds (cadTuplePoint (cadAffineParameterPoint y v q) ![a,c,l,r,z])↔z∈C y v q a c l r)∧
        ∀y∈V,∀v:Ambient n,∀q a c l r:ℝ,a<c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→
          (∀t∈Ioo a c,DifferentiableAt ℝ (fun s=>q+⟪v,X y s⟫_ℝ) t)→
          ∀t∈Ioo a c,∃z∈C y v q a c l r,
            |q+⟪v,X y t⟫_ℝ-z|≤(((cadFarUniformConstantPoly m n).eval E:ℕ):ℝ)*
              markerDistance l r t*|deriv (fun s=>q+⟪v,X y s⟫_ℝ) t|:=by
  have H:=actual_universal_affine_column_graph_quantitative V S X A hAS hAD hA
  obtain ⟨B,hBS,hBD,C,hC,hT⟩:=actual_lemma_5_2_uniform_full H
  refine ⟨B,?_,?_,fun y v q a c l r=>C (cadAffineParameterPoint y v q) a c l r,?_,?_⟩
  · simpa [cadFarUniformWitnessPoly,Polynomial.eval_comp] using hBS
  · simpa [cadFarUniformWitnessPoly,Polynomial.eval_comp] using hBD
  · intro y hy v q a c l r
    have hp:cadAffineParameterPoint y v q∈affineParamY ⁻¹' V:=by simpa [affineParamY_exact] using hy
    have H:=hC _ hp a c l r
    simpa [cadFarUniformCardPoly,Polynomial.eval_comp] using H
  · intro y hy v q a c l r hac hDom hSub hDiff t ht
    have hp:cadAffineParameterPoint y v q∈affineParamY ⁻¹' V:=by simpa [affineParamY_exact] using hy
    have hEq:universalAffineValue X (cadAffineParameterPoint y v q)=(fun s=>q+⟪v,X y s⟫_ℝ):=by
      funext s
      simp [universalAffineValue,affineParamY_exact,affineParamC_exact,affineParamQ_exact,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
    have hD:∀t∈Ioo a c,DifferentiableAt ℝ (universalAffineValue X (cadAffineParameterPoint y v q)) t:=by
      rw [hEq];exact hDiff
    obtain ⟨z,hz,hzB⟩:=hT _ hp a c l r hac (by simpa [affineParamY_exact] using hDom) hSub hD t ht
    refine ⟨z,hz,?_⟩
    simpa [cadFarUniformConstantPoly,Polynomial.eval_comp,hEq] using hzB

end
end R604
