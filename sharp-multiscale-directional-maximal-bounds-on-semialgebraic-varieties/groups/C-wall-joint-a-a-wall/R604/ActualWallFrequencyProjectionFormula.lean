module
public import R604.PublicPaperVocabulary
public import R604.ActualWallFrequencyFormula

@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial Polynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: wallFrequencySet

/-- The actual variable-frequency projection of all zero columns on a
fixed semialgebraic component is again semialgebraic, using genuine
quantifier elimination rather than projection of an arbitrary Borel set. -/
theorem actual_wall_frequencySet_measurable {k n d D M:ℕ}
    (S C:Set (Ambient k))(hCS:C⊆S)(hC:SemialgebraicComplexity M C)
    (X:Fin d→Ambient k→Ambient n)(A:Fin d→SAExpr (k+n))
    (hA:∀i z v,(A i).holds (concatAmbient z v)↔z∈S∧v=X i z):
    MeasurableSet (wallFrequencySet C X):=by
  obtain ⟨b,hbS,hbD,hb⟩:=hC
  let f:Fin (k+n)→MvPolynomial (Fin (n+(k+n))) ℝ:=fun i=>MvPolynomial.X (Fin.natAdd n i)
  let g:Fin k→MvPolynomial (Fin (n+(k+n))) ℝ:=fun i=>MvPolynomial.X (Fin.natAdd n (Fin.castAdd n i))
  let p:Fin n→MvPolynomial (Fin (n+(k+n))) ℝ:=fun i=>MvPolynomial.X (Fin.castAdd (k+n) i)
  let q:Fin n→MvPolynomial (Fin (n+(k+n))) ℝ:=fun i=>MvPolynomial.X (Fin.natAdd n (Fin.natAdd k i))
  let Q:=cadInnerProductPolynomial p q
  have hf:∀ξ:Ambient n,∀z:Ambient k,∀v:Ambient n,
      saPolynomialMap f (concatAmbient ξ (concatAmbient z v))=concatAmbient z v:=by
    intro ξ z v;ext i;simp [saPolynomialMap,f,concatAmbient,saEval]
  have hg:∀ξ:Ambient n,∀z:Ambient k,∀v:Ambient n,
      saPolynomialMap g (concatAmbient ξ (concatAmbient z v))=z:=by
    intro ξ z v;ext i;simp [saPolynomialMap,g,concatAmbient,saEval]
  have hQ:∀ξ:Ambient n,∀z:Ambient k,∀v:Ambient n,
      saEval Q (concatAmbient ξ (concatAmbient z v))=⟪ξ,v⟫_ℝ:=by
    intro ξ z v;rw [cadInnerProductPolynomial_eval];congr 1
    · ext i;simp [cadVectorEval,p,concatAmbient,saEval]
    · ext i;simp [cadVectorEval,q,concatAmbient,saEval]
  let F:Fin d→SAExpr (n+(k+n)):=fun i=>.conj (.conj ((A i).subst f) (b.subst g)) (.eqZero Q)
  let G:SAExpr (n+(k+n)):=SAExpr.orList (Finset.univ.toList.map F)
  have hGe:∀ξ:Ambient n,∀z:Ambient k,∀v:Ambient n,
      G.holds (concatAmbient ξ (concatAmbient z v))↔z∈C∧∃i,v=X i z∧⟪ξ,v⟫_ℝ=0:=by
    intro ξ z v
    have H:∀i,(F i).holds (concatAmbient ξ (concatAmbient z v))↔
        (z∈S∧v=X i z)∧z∈C∧⟪ξ,v⟫_ℝ=0:=by
      intro i
      simp only [F,SAExpr.holds,SAExpr.subst_holds,hf,hg,hA,hQ]
      have H':b.holds z↔z∈C:=by rw [←hb];rfl
      rw [H']
      change ((z∈S∧v=X i z)∧z∈C)∧saEval Q (concatAmbient ξ (concatAmbient z v))=0↔_
      rw [hQ]
      tauto
    unfold G
    rw [SAExpr.orList_exact]
    simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,⟨i,rfl⟩,ha⟩
      obtain ⟨⟨hz,hv⟩,hC,hQ⟩:=(H i).mp ha
      exact ⟨hC,i,hv,hQ⟩
    · rintro ⟨hz,i,hv,hQ⟩
      exact ⟨F i,⟨i,rfl⟩,(H i).mpr ⟨⟨hCS hz,hv⟩,hz,hQ⟩⟩
  obtain ⟨B,hB⟩:=actual_semialgebraic_projected_set_qualitative G
  have hEq:wallFrequencySet C X={ξ:Ambient n|∃w:Ambient (k+n),G.holds (concatAmbient ξ w)}:=by
    ext ξ
    constructor
    · rintro ⟨z,hz,i,hXi⟩
      exact ⟨concatAmbient z (X i z),(hGe _ _ _).mpr ⟨hz,i,rfl,hXi⟩⟩
    · rintro ⟨w,hw⟩
      let z:Ambient k:=WithLp.toLp 2 (fun i=>w (Fin.castAdd n i))
      let v:Ambient n:=WithLp.toLp 2 (fun i=>w (Fin.natAdd k i))
      have hw':concatAmbient z v=w:=by ext i;induction i using Fin.addCases <;> simp [concatAmbient,z,v]
      rw [←hw'] at hw
      obtain ⟨hz,i,hv,hξ⟩:=(hGe ξ z v).mp hw
      exact ⟨z,hz,i,hv▸hξ⟩
  rw [hEq]
  exact hB.measurableSet

end
end R604
