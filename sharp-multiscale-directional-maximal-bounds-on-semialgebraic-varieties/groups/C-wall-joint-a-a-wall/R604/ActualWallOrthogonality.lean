module
public import R604.PublicPaperVocabulary
public import R604.ActualWallFrequencyProjectionFormula

@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial Polynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: wallOverlapPoly

/-- The exact geometric projection family over actual components of
the complement of the polynomial wall has squared-energy overlap
with exponent k-1, not k. The actual nonvanishing normalized columns
are retained; all real frequencies except a null set are handled. -/
theorem actual_wall_projection_overlap {k n d D L M:ℕ}(hk:0<k)(hL:1≤L)
    (S:Set (Ambient k))(hS:SemialgebraicComplexity M S)
    (X:Fin d→Ambient k→Ambient n)(hX:∀i,∀z∈S,X i z≠0)
    (A:Fin d→SAExpr (k+n))(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i z v,(A i).holds (concatAmbient z v)↔z∈S∧v=X i z)
    (Q:MvPolynomial (Fin k) ℝ)(hQ:Q.totalDegree≤L)
    (I:Finset (actualTopologicalComponents {z∈S|saEval Q z≠0})):
    ∃hΓ:∀C:actualTopologicalComponents {z∈S|saEval Q z≠0},MeasurableSet (wallFrequencySet C.val X),
      ∀f:AmbientL2 n,∑C∈I,‖actualFrequencyProjection n (wallFrequencySet C.val X) (hΓ C) f‖^2≤
      (((wallOverlapPoly k n d).eval D*L^(k-1):ℕ):ℝ)*‖f‖^2:=by
  let T:={z∈S|saEval Q z≠0}
  obtain ⟨b,hbS,hbD,hb⟩:=hS
  let b':SAExpr k:=.conj b (.neg (.eqZero Q))
  have hb':b'.denotation=T:=by
    ext z
    change b.holds z∧¬saEval Q z=0↔_
    have H:b.holds z↔z∈S:=by rw [←hb];rfl
    rw [H]
    rfl
  have hT:SemialgebraicComplexity (max b'.size b'.degree) T:=⟨b',le_max_left _ _,le_max_right _ _,hb'⟩
  have hΓ:∀C:actualTopologicalComponents T,MeasurableSet (wallFrequencySet C.val X):=by
    intro C
    obtain ⟨M',hC⟩:=actual_semialgebraic_component_complexity hT C
    exact actual_wall_frequencySet_measurable (D:=D) S C.val
      (fun z hz=>(actual_component_subset C hz).1) hC X A hA
  refine ⟨hΓ,?_⟩
  intro f
  apply actual_projection_square_overlap n I (fun C=>wallFrequencySet C.val X) hΓ (by positivity)
  filter_upwards [actual_wall_generic_zero_dimension hk S X hX] with ξ hξ
  let Y:={z∈S|∃i,⟪ξ,X i z⟫_ℝ=0}
  let U:={z∈Y|saEval Q z≠0}
  have hY:=actual_wall_zero_union_complexity S X A hAS hAD hA ξ
  have HC:=actual_general_mixed_branch_count hY hξ Q hQ hL
  have hSub:U⊆T:=fun z hz=>⟨hz.1.1,hz.2⟩
  have hCount:=actual_component_hit_count hSub HC.1 I
  have hEq:actualFrequencyMultiplicity I (fun C=>wallFrequencySet C.val X) ξ=
      (I.filter (fun C=>(C.val∩U).Nonempty)).card:=by
    unfold actualFrequencyMultiplicity
    congr 1
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hI,z,hz,i,hi⟩
      have hzT: z∈T:=actual_component_subset C hz
      exact ⟨hI,z,hz,⟨hzT.1,i,hi⟩,hzT.2⟩
    · rintro ⟨hI,z,hz,hzU⟩
      obtain ⟨i,hi⟩:=hzU.1.2
      exact ⟨hI,z,hz,i,hi⟩
  rw [hEq]
  have H:=hCount.trans HC.2
  change _≤(actualBranchCoefficientPoly k).eval ((wallZeroBudgetPoly k n d).eval D)*L^(k-1) at H
  rw [wallOverlapPoly,Polynomial.eval_comp]
  exact_mod_cast H

end
end R604
